/-
The group of diffeomorphisms isotopic to the identity relative to half discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.LoopsComponents
import Canon.Lemmas.StatementNotions.OpenModuli.SmoothGroup

/-!
# Diffeomorphisms isotopic to the identity relative to half discs

The diffeomorphisms of a compact surface which are joined to the identity by diffeomorphisms that
fix a set `K` form a group with smooth families. If `K` can be squeezed to boundary points and the
loops that fix `K` twist no boundary circle, the loops of this group contract.

## Main definitions and results

* `StatementNotions.OpenModuli.isotopyGroup`, `StatementNotions.OpenModuli.smoothIsotopyGroup`.
* `StatementNotions.OpenModuli.loopsContract_smoothIsotopyGroup`.
-/

open Set Function Topology Manifold HigherBord
open StableMappingClass.EarleEells StableMappingClass.Classifying
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

section Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (K : Set M)

/-- The diffeomorphisms joined to the identity by diffeomorphisms that fix the points of a set. -/
def isotopyGroup : Subgroup (Equiv.Perm M) where
  carrier := {φ | ∃ F : Move I ℝ M, (∀ x, F.toFun (0, x) = x) ∧ (∀ x, F.toFun (1, x) = φ x) ∧
    ∀ t, ∀ x ∈ K, F.toFun (t, x) = x}
  one_mem' := ⟨Move.refl I ℝ M, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro φ ψ ⟨F, hF0, hF1, hFK⟩ ⟨G, hG0, hG1, hGK⟩
    have hval : ∀ t x, (F.mul G).toFun (t, x) = F.toFun (t, G.toFun (t, x)) := fun _ _ => rfl
    exact ⟨F.mul G, fun x => by rw [hval, hG0, hF0], fun x => by rw [hval, hG1, hF1]; rfl,
      fun t x hx => by rw [hval, hGK t x hx, hFK t x hx]⟩
  inv_mem' := by
    rintro φ ⟨F, hF0, hF1, hFK⟩
    refine ⟨F.symm, fun x => invFun_eq_of_toFun_eq F (hF0 x), fun x => ?_,
      fun t x hx => invFun_eq_of_toFun_eq F (hFK t x hx)⟩
    refine F.injective 1 ?_
    show F.toFun (1, F.invFun (1, x)) = F.toFun (1, φ⁻¹ x)
    rw [F.right_inv, hF1]
    exact (φ.apply_symm_apply x).symm

variable {I K}

/-- The members of a family of diffeomorphisms that fix a set, one of which is the identity, lie in
the group. -/
theorem mem_isotopyGroup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : Move I V M)
    (hK : ∀ v, ∀ x ∈ K, F.toFun (v, x) = x) {v₀ : V} (h₀ : ∀ x, F.toFun (v₀, x) = x) (v : V) :
    (⟨fun x => F.toFun (v, x), fun x => F.invFun (v, x), F.left_inv v, F.right_inv v⟩ :
      Equiv.Perm M) ∈ isotopyGroup I K :=
  ⟨F.comap (fun t : ℝ => v₀ + t • (v - v₀))
    (contDiff_const.add (contDiff_id.smul contDiff_const)), fun x => by
      show F.toFun (v₀ + (0 : ℝ) • (v - v₀), x) = x
      rw [zero_smul, add_zero, h₀], fun x => by
      show F.toFun (v₀ + (1 : ℝ) • (v - v₀), x) = F.toFun (v, x)
      rw [one_smul, add_sub_cancel], fun t x hx => hK _ x hx⟩

/-- The elements of the group fix the set. -/
theorem isotopyGroup_apply_eq {φ : Equiv.Perm M} (hφ : φ ∈ isotopyGroup I K) {x : M} (hx : x ∈ K) :
    φ x = x := by
  obtain ⟨F, -, h1, hK⟩ := hφ
  exact (h1 x).symm.trans (hK 1 x hx)

variable (I K)

/-- The smooth families in the group. -/
def smoothIsotopyGroup : SmoothGroup (isotopyGroup I K) where
  IsFamily {V} _ _ f := ∃ F : Move I V M, ∀ v x, F.toFun (v, x) = (f v : Equiv.Perm M) x
  one := ⟨Move.refl I _ M, fun _ _ => rfl⟩
  comp := fun ⟨F, hF⟩ hσ => ⟨F.comap _ hσ, fun _ _ => hF _ _⟩
  mul := fun ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F.mul G, fun v x => by
    show F.toFun (v, G.toFun (v, x)) = _
    rw [hG, hF]
    rfl⟩
  inv {V} _ _ f := fun ⟨F, hF⟩ => ⟨F.symm, fun v x => F.injective v (by
    show F.toFun (v, F.invFun (v, x)) = F.toFun (v, (f v : Equiv.Perm M)⁻¹ x)
    rw [F.right_inv, hF]
    exact ((f v : Equiv.Perm M).apply_symm_apply x).symm)⟩

/-- Every element is joined to the unit by a smooth family. -/
theorem isPathConnected_smoothIsotopyGroup : (smoothIsotopyGroup I K).IsPathConnected := by
  rintro ⟨φ, F, h0, h1, hK⟩
  set F' : Move I ℝ M := F.comap (fun t => 1 - t) (contDiff_const.sub contDiff_id)
  refine ⟨fun t => ⟨_, mem_isotopyGroup F' (fun t x hx => hK _ x hx) (v₀ := 1) (fun x => ?_) t⟩,
    ⟨F', fun _ _ => rfl⟩, Subtype.ext (Equiv.ext fun x => ?_), Subtype.ext (Equiv.ext fun x => ?_)⟩
  · show F.toFun (1 - 1, x) = x
    rw [sub_self, h0]
  · show F.toFun (1 - 0, x) = φ x
    rw [sub_zero, h1]
  · show F.toFun (1 - 1, x) = x
    rw [sub_self, h0]

end Group

section Twist

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Loops over the line that fix the points of a set twist no boundary circle. -/
def TwistsNone (K : Set S) : Prop :=
  ∀ f : Move (𝓡∂ 2) ℝ S, f.IsLoop → (∀ t, ∀ x ∈ K, f.toFun (t, x) = x) →
    ∀ c : EuclideanHalfSpace 1 × Circle → S,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c → Injective c → NoTwist f c

/-- It is enough to look at loops over lines. -/
theorem TwistsNone.noTwist {K : Set S} (h : TwistsNone K) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {f : Move (𝓡∂ 2) P S} (hf : f.IsLoop)
    (hK : ∀ p, ∀ x ∈ K, f.toFun (p, x) = x) {c : EuclideanHalfSpace 1 × Circle → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c) :
    NoTwist f c := by
  obtain ⟨R, hR⟩ := hf
  refine fun θ hθ hθc => ⟨R, fun p p' hp hp' => ?_⟩
  -- a path that comes from the direction of `p` and leaves in that of `p'`
  set a : ℝ → ℝ := fun t => -t * Real.smoothTransition (-t) with ha
  have has : ContDiff ℝ ∞ a := contDiff_neg.mul (Real.smoothTransition.contDiff.comp contDiff_neg)
  set γ : ℝ → P := fun t => a t • p + a (-t) • p' with hγ
  have hγs : ContDiff ℝ ∞ γ :=
    (has.smul contDiff_const).add ((has.comp contDiff_neg).smul contDiff_const)
  have hneg : ∀ t, 1 ≤ t → γ (-t) = t • p := fun t ht => by
    simp only [hγ, ha, neg_neg]
    rw [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.zero_of_nonpos (by linarith),
      mul_one, mul_zero, zero_smul, add_zero]
  have hpos : ∀ t, 1 ≤ t → γ t = t • p' := fun t ht => by
    simp only [hγ, ha, neg_neg]
    rw [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.zero_of_nonpos (by linarith),
      mul_one, mul_zero, zero_smul, zero_add]
  have hfar : ∀ t, 1 ≤ |t| → R ≤ ‖γ t‖ := fun t ht => by
    rcases le_abs'.1 ht with h1 | h1
    · have h2 := hneg (-t) (by linarith)
      rw [neg_neg] at h2
      rw [h2, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg p]
    · rw [hpos t h1, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg p']
  have hloop : ∀ (t : ℝ) x, 1 ≤ ‖t‖ → (f.comap γ hγs).toFun (t, x) = x := fun t x ht =>
    hR _ x (hfar t ht)
  have h1 := (h (f.comap γ hγs) ⟨1, hloop⟩ (fun t x hx => hK _ x hx) c hc hinj).eq_of_le hinj
    one_pos hloop (θ := fun t => θ (γ t)) (hθ.comp hγs.continuous) (fun t => hθc (γ t))
    (p := -1) (p' := 1) (by simp) (by simp)
  simpa only [hneg 1 le_rfl, hpos 1 le_rfl, one_smul] using h1

end Twist

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- Loops of the group contract. -/
theorem loopsContract_smoothIsotopyGroup (o : Orientation (𝓡∂ 2) S)
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) {K X : Set S}
    (hKX : IsSqueezable K X) (hX : X ⊆ (𝓡∂ 2).boundary S) (hK : TwistsNone K) :
    (smoothIsotopyGroup (𝓡∂ 2) K).LoopsContract := by
  rintro n k ⟨f, hf⟩ ⟨R, hR⟩
  have hfK : ∀ p, ∀ x ∈ K, f.toFun (p, x) = x := fun p x hx =>
    (hf p x).trans (isotopyGroup_apply_eq (k p).2 hx)
  have hloop : f.IsLoop := ⟨R, fun p x hp => by rw [hf, hR p hp]; rfl⟩
  obtain ⟨F, h0, h1, ⟨R', hR'⟩, hFK⟩ := homotopicRel_refl_of_boundary o hb hKX hX hloop hfK
    fun c hc hinj => hK.noTwist hloop hfK hc hinj
  refine ⟨R', fun q => ⟨_, mem_isotopyGroup F (fun q x hx => hFK q.1 q.2 x hx) (v₀ := (1, 0))
    (fun x => h1 0 x) q⟩, ⟨F, fun _ _ => rfl⟩, fun p => Subtype.ext (Equiv.ext fun x => ?_),
    fun p => Subtype.ext (Equiv.ext fun x => h1 p x),
    fun t p hp => Subtype.ext (Equiv.ext fun x => hR' t p x hp)⟩
  exact (h0 p x).trans (hf p x)

end StatementNotions.OpenModuli
