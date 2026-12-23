/-
Families of classes with gluing laws and their first differences.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.DegreePart
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Facts

/-!
# Gluing families and tangent families

A gluing family assigns classes on the moduli spaces to vectors, compatibly with relabelling and
with both gluings, the glued slots contracted by `η⁻¹`; the unit plays no part.  A tangent family
of degree `q` at numbers `w` satisfies the linearised laws.  The first difference of two gluing
families with the numbers `w` in degree zero is tangent at `w`.

## Main definitions

* `StableMappingClass.Recon.IsGluingFamily η hη O`: the gluing laws.
* `StableMappingClass.Recon.IsTangentFamily η hη w q Δ`: the linearised laws.
* `StableMappingClass.Recon.TangentVanishesStably M Δ`: vanishing on smooth curves of large genus.
* `StableMappingClass.Recon.IsCappingNondegenerate η hη w`: gluing a component with one more
  point at a point is onto `V`.

## Main results

* `StableMappingClass.Recon.IsGluingFamily.of_cohFT`: the classes of a theory.
* `StableMappingClass.Recon.IsGluingFamily.isTangentFamily_degreePart_sub`: the first difference.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (η : LinearMap.BilinForm ℂ V) (hη : η.Nondegenerate)

/-- The gluing laws of a family of multilinear classes. -/
structure IsGluingFamily
    (O : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))) :
    Prop where
  /-- Natural in the labels. -/
  relabel : ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → V),
    ComplexCohomology.pullback (M.relabel σ).hom (O g n v) = O g n (v ∘ σ)
  /-- The law of the separating gluing. -/
  glueSep : ∀ g n g₁ n₁ g₂ n₂ (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ V) (v : Fin n → V),
    ComplexCohomology.pullback (M.glueSep h h').hom (O g n v) =
      ∑ i, ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (O g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i))) *
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (O g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
            (η.dualBasis hη b i)))
  /-- The law of the non-separating gluing, with a point. -/
  glueNonsep : ∀ g g' n (h : g' + 1 = g), 1 ≤ n → 2 < 2 * g' + (n + 2) →
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ V) (v : Fin n → V),
    ComplexCohomology.pullback (M.glueNonsep h).hom (O g n v) =
      ∑ i, O g' (n + 2) (Fin.snoc (Fin.snoc v (b i)) (η.dualBasis hη b i))

/-- The gluing laws linearised at the numbers `w`, for classes of degree `q`. -/
structure IsTangentFamily (w : ∀ _g n : ℕ, (Fin n → V) → ℂ) (q : ℕ)
    (Δ : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))) :
    Prop where
  /-- The values have degree `q`. -/
  isPureDegree : ∀ g n, 2 < 2 * g + n → ∀ v, IsPureDegree q (Δ g n v)
  /-- Natural in the labels. -/
  relabel : ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → V),
    ComplexCohomology.pullback (M.relabel σ).hom (Δ g n v) = Δ g n (v ∘ σ)
  /-- The linearised law of the separating gluing. -/
  glueSep : ∀ g n g₁ n₁ g₂ n₂ (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ V) (v : Fin n → V),
    ComplexCohomology.pullback (M.glueSep h h').hom (Δ g n v) =
      ∑ i, (w g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
              (η.dualBasis hη b i)) •
          ComplexCohomology.pullback
            (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
            (Δ g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i))) +
        w g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i)) •
          ComplexCohomology.pullback
            (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
            (Δ g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
              (η.dualBasis hη b i))))
  /-- The law of the non-separating gluing, with a point. -/
  glueNonsep : ∀ g g' n (h : g' + 1 = g), 1 ≤ n → 2 < 2 * g' + (n + 2) →
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℂ V) (v : Fin n → V),
    ComplexCohomology.pullback (M.glueNonsep h).hom (Δ g n v) =
      ∑ i, Δ g' (n + 2) (Fin.snoc (Fin.snoc v (b i)) (η.dualBasis hη b i))

/-- Gluing a component of genus `G` with one more point at a point is onto: every vector is
`∑ w(e, b^i) b_i` for some `e`. -/
def IsCappingNondegenerate (w : ∀ _g n : ℕ, (Fin n → V) → ℂ) : Prop :=
  ∀ (G : ℕ) (z : V) (r : ℕ) (b : Module.Basis (Fin r) ℂ V), 1 ≤ G →
    ∃ e, ∑ i, w G 2 ![e, η.dualBasis hη b i] • b i = z

/-- The family vanishes on the smooth curves of all large genera with a marked point. -/
def TangentVanishesStably (M : ModuliIntersectionData.{1})
    (Δ : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))) :
    Prop :=
  ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → ∀ v,
    ComplexCohomology.pullback (smoothInclusion M G m) (Δ G m v) = 0

variable {η hη}

/-- **The classes of a theory are a gluing family.** -/
theorem IsGluingFamily.of_cohFT (F : UnitalCohFT M V) :
    IsGluingFamily F.pairing F.pairing_nondegenerate F.omega where
  relabel _ _ hs σ v := F.omega_relabel hs σ v
  glueSep _ _ _ _ _ _ h h' h₁ h₂ _ b v := F.omega_glueSep h h' h₁ h₂ b v
  glueNonsep _ _ _ h _ hs _ b v := F.omega_glueNonsep h hs b v

/-- The part of least degree in which two products differ. -/
theorem degreePart_mul_first_sub {X : Type 1} [TopologicalSpace X] {q : ℕ} (hq : 1 ≤ q)
    {x x' y y' : ComplexCohomology X}
    (hx' : ∀ p < q, degreePart X p x = degreePart X p x')
    (hy' : ∀ p < q, degreePart X p y = degreePart X p y') :
    degreePart X q (x * y) - degreePart X q (x' * y') =
      (degreePart X q x - degreePart X q x') * degreePart X 0 y +
        degreePart X 0 x * (degreePart X q y - degreePart X q y') := by
  rw [degreePart_mul, degreePart_mul, ← Finset.sum_sub_distrib,
    Finset.sum_eq_add (q, 0) (0, q) (by simp; omega) (fun p hp hne => ?_)
      (fun hmem => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero q)) hmem)
      (fun hmem => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add q)) hmem)]
  · rw [← hx' 0 hq, ← hy' 0 hq, sub_mul, mul_sub]
  · obtain ⟨p₁, p₂⟩ := p
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [ne_eq, Prod.mk.injEq, not_and] at hne
    rw [hx' p₁ (by omega), hy' p₂ (by omega), sub_self]

omit [FiniteDimensional ℂ V] in
/-- **The first difference of two gluing families is tangent.** -/
theorem IsGluingFamily.isTangentFamily_degreePart_sub
    {O P : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))}
    (hO : IsGluingFamily η hη O) (hP : IsGluingFamily η hη P)
    {w : ∀ _g n : ℕ, (Fin n → V) → ℂ} {q : ℕ} (hq : 1 ≤ q)
    (hO0 : ∀ g n, 2 < 2 * g + n → ∀ v, degreePart (M.space g n) 0 (O g n v) = w g n v • 1)
    (h : ∀ p < q, ∀ g n, 1 ≤ n → 2 < 2 * g + n → ∀ v,
      degreePart (M.space g n) p (O g n v) = degreePart (M.space g n) p (P g n v)) :
    IsTangentFamily η hη w q fun g n =>
      (degreePart (M.space g n) q).compMultilinearMap (O g n - P g n) where
  isPureDegree g n _ v := isPureDegree_degreePart q _
  relabel g n hs σ v := by
    simp only [LinearMap.compMultilinearMap_apply, _root_.sub_apply]
    rw [← degreePart_pullback, map_sub (ComplexCohomology.pullback _), hO.relabel g n hs,
      hP.relabel g n hs]
  glueNonsep g g' n hg h0 hs r b v := by
    simp only [LinearMap.compMultilinearMap_apply, _root_.sub_apply]
    rw [← degreePart_pullback, map_sub (ComplexCohomology.pullback _),
      hO.glueNonsep g g' n hg h0 hs r b, hP.glueNonsep g g' n hg h0 hs r b,
      ← Finset.sum_sub_distrib, map_sum]
  glueSep g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ r b v := by
    simp only [LinearMap.compMultilinearMap_apply, _root_.sub_apply]
    rw [← degreePart_pullback, map_sub (ComplexCohomology.pullback _),
      hO.glueSep g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ r b, hP.glueSep g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ r b,
      map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [degreePart_mul_first_sub hq
      (fun p hp => by rw [degreePart_pullback, degreePart_pullback, h p hp _ _ (by omega) h₁])
      (fun p hp => by rw [degreePart_pullback, degreePart_pullback, h p hp _ _ (by omega) h₂])]
    simp only [degreePart_pullback, hO0 _ _ h₁, hO0 _ _ h₂, map_smul, map_one, map_sub,
      mul_smul_comm, smul_mul_assoc, one_mul, mul_one]

end StableMappingClass.Recon
