/-
Framed curves over the smooth points of Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Transport
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus
import Canon.Lemmas.StableMappingClass.Recon.Gysin.SelectMarks
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Smooth

/-!
# Framed curves over the smooth points

A model of intersection data identifies the spaces with the spaces of stable curves so that the
points off the boundary are the smooth curves and, on these, relabelling and forgetting permute
and drop marks.  Deligne–Mumford data have one.  Through it the space of framed curves is a torus
quotient over the smooth points and forgetting all but one mark lifts to keeping the vector at
that mark.  So free generation by the classes `κ` on framed curves gives free generation by `κ`
and `ψ` on the smooth points.

## Main definitions

* `StableMappingClass.Recon.SmoothModel M`.
* `StableMappingClass.Recon.SmoothModel.framedProj`: from framed curves to smooth points.

## Main results

* `StableMappingClass.Recon.exists_smoothModel`.
* `StableMappingClass.Recon.SmoothModel.markMap_framedProj`.
* `StableMappingClass.Recon.SmoothModel.isFreelyGeneratedAt`.
-/

open Set Function AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- **A model of the smooth points of intersection data**: the spaces are those of stable curves,
the boundary points are the curves with nodes, and relabelling and forgetting smooth curves
permute and drop marks. -/
structure SmoothModel (M : ModuliIntersectionData.{1}) where
  /-- The identification. -/
  equiv : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n
  mem_boundary_iff : ∀ (g n : ℕ) (C : StableNodalCurve g n),
    (equiv g n).symm (.mk C) ∈ M.toModularGluingData.boundary g n ↔ C.nodes ≠ 0
  relabel_eq : ∀ (g n : ℕ) (hg : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))
    (C : StableNodalCurve g n) (hC : C.nodes = 0),
    equiv g n (M.relabel σ ((equiv g n).symm (.mk C))) =
      .mk (selectMarks C hC σ.symm.injective hg)
  forget_eq : ∀ (g n : ℕ) (hg : 2 < 2 * g + n) (C : StableNodalCurve g (n + 1)) (hC : C.nodes = 0),
    equiv g n (M.forget hg ((equiv g (n + 1)).symm (.mk C))) =
      .mk (selectMarks C hC (Fin.castSucc_injective n) hg)

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

/-- **Deligne–Mumford data have a model of their smooth points**, carrying relabelling, forgetting
and the gluing maps to those of curves. -/
theorem exists_smoothModel (hM : M.IsDeligneMumford) : ∃ E : SmoothModel M,
    (∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : M.space g n),
      E.equiv g n (M.relabel σ x) = relabelMap g σ (E.equiv g n x)) ∧
    (∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      E.equiv g n (M.glueSep h h' (x, y)) =
        glueSepMap h h' (E.equiv g₁ (n₁ + 1) x, E.equiv g₂ (n₂ + 1) y)) ∧
    (∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      E.equiv g n (M.glueNonsep h x) = glueNonsepMap h (E.equiv g' (n + 2) x)) ∧
    ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      E.equiv g n (M.forget h x) = forgetClass h (E.equiv g (n + 1) x) := by
  obtain ⟨e, hrel, hsep, hnonsep, -, hforget, -⟩ := hM
  refine ⟨⟨e, fun g n C => ⟨nodes_ne_zero_of_mem_boundary M e hrel hsep hnonsep,
    mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep C⟩, fun g n hg σ C hC => ?_,
    fun g n hg C hC => ?_⟩, relabel_eq_relabelMap hrel, glueSep_eq_glueSepMap hsep,
    fun g g' n h x => ?_, fun g n h x => ?_⟩
  · obtain ⟨D, f, hP, hm, hD⟩ := exists_relabelled (selectMarks C hC σ.symm.injective hg) σ
    have h : StableNodalCurve.Moduli.mk D = .mk C :=
      ((mk_eq_mk_iff (C := C) (D := D)).2 ⟨f, hP, fun j => (hm j).trans
        (congrArg f.toEquiv (congrArg C.mark (σ.symm_apply_apply j)))⟩).symm
    rw [← h]
    exact hrel g n σ D _ hD
  · obtain ⟨D, f, hD, hm, hst⟩ := exists_forget_smooth hg hC
    refine (hforget g n hg C D hst).trans (mk_eq_mk_iff.2 ⟨f, ?_, hm⟩).symm
    rw [nodePairs_eq_empty
      (show (selectMarks C hC (Fin.castSucc_injective n) hg).nodes = 0 from hC),
      nodePairs_eq_empty hD, image_empty]
  · obtain ⟨C₀, hC₀⟩ := exists_mk_eq (e g' (n + 2) x)
    obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_nonsep h) fun _ => C₀
    show e g n _ = glueNonsepMap h (e g' (n + 2) x)
    rw [← hC₀, glueNonsepMap_eq h hD, ← hnonsep g g' n h C₀ D hD, hC₀,
      Homeomorph.symm_apply_apply]
  · obtain ⟨C', hC'⟩ := exists_mk_eq (e g (n + 1) x)
    obtain ⟨C, hC⟩ := exists_isStabilisation h C'
    show e g n _ = forgetClass h (e g (n + 1) x)
    rw [← hC', forgetClass_eq h hC, ← hforget g n h C' C hC, hC', Homeomorph.symm_apply_apply]

namespace SmoothModel

variable (E : SmoothModel M)

/-- A point off the boundary is a smooth curve. -/
theorem exists_smooth_eq {x : M.space g n} (hx : x ∉ M.toModularGluingData.boundary g n) :
    ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ E.equiv g n x = .mk C := by
  obtain ⟨C, hC⟩ := exists_mk_eq (E.equiv g n x)
  refine ⟨C, by_contra fun h => hx ?_, hC.symm⟩
  rw [← (E.equiv g n).symm_apply_apply x, ← hC]
  exact (E.mem_boundary_iff g n C).2 h

/-- A smooth curve is off the boundary. -/
theorem symm_notMem {C : StableNodalCurve g n} (hC : C.nodes = 0) :
    (E.equiv g n).symm (.mk C) ∉ M.toModularGluingData.boundary g n := fun h =>
  (E.mem_boundary_iff g n C).1 h hC

/-- The points off the boundary are the smooth curves. -/
def smoothHomeomorph (g n : ℕ) :
    {x : StableNodalCurve.Moduli g n // ∃ C, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x} ≃ₜ
      ((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n)) :=
  (E.equiv g n).symm.subtype fun x => by
    refine ⟨fun ⟨C, hC, h⟩ => h ▸ E.symm_notMem hC, fun h => ?_⟩
    obtain ⟨C, hC, hx⟩ := E.exists_smooth_eq h
    exact ⟨C, hC, hx.symm.trans ((E.equiv g n).apply_symm_apply x)⟩

/-- The smooth point of a framed curve. -/
def framedProj (hc : Continuous (FramedModuli.forget (g := g) (n := n))) :
    C(FramedModuli g n, ((M.toModularGluingData.boundary g n)ᶜ : Set (M.space g n))) :=
  ⟨fun a => ⟨(E.equiv g n).symm a.forget, Quotient.inductionOn a fun X =>
      E.symm_notMem X.nodes_eq⟩,
    ((E.equiv g n).symm.continuous.comp hc).subtype_mk _⟩

/-- **Framed curves are a torus quotient over the smooth points** when they are one over the
smooth curves. -/
theorem isTorusQuotient_framedProj (hc : Continuous (FramedModuli.forget (g := g) (n := n)))
    {p : C(FramedModuli g n,
      {x : StableNodalCurve.Moduli g n // ∃ C, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x})}
    (hp₀ : ∀ a, (p a).1 = a.forget) (hp : IsTorusQuotient (ι := Fin n) p) :
    IsTorusQuotient (ι := Fin n) (E.framedProj hc) := by
  have h : E.framedProj hc = (E.smoothHomeomorph g n : C(_, _)).comp
      (p.comp ((Homeomorph.refl (FramedModuli g n)).symm : C(_, _))) :=
    ContinuousMap.ext fun a => Subtype.ext (congrArg (E.equiv g n).symm (hp₀ a)).symm
  rw [h]
  exact hp.of_homeomorph (Homeomorph.refl _) (E.smoothHomeomorph g n) fun _ _ => rfl

variable (hforget : ∀ g n (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
  x ∉ M.toModularGluingData.boundary g (n + 1) →
    M.forget h x ∉ M.toModularGluingData.boundary g n)
  (hrelabel : ∀ g n (σ : Equiv.Perm (Fin n)) (x : M.space g n),
    x ∉ M.toModularGluingData.boundary g n →
      M.relabel (g := g) σ x ∉ M.toModularGluingData.boundary g n)

/-- Forgetting all points but the first keeps the first mark. -/
theorem equiv_forgetToOne (hg : 1 ≤ g) : ∀ (k : ℕ)
    (x : ((M.toModularGluingData.boundary g (k + 1))ᶜ : Set (M.space g (k + 1))))
    (C : StableNodalCurve g (k + 1)) (hC : C.nodes = 0), E.equiv g (k + 1) x.1 = .mk C →
      E.equiv g 1 (forgetToOne hforget hg k x).1 =
        .mk (selectMarks C hC (injective_of_subsingleton fun _ : Fin 1 => (0 : Fin (k + 1)))
          (by omega))
  | 0, x, C, _, hx => hx.trans (mk_eq_mk_iff.2 ⟨biholRefl C.carrier, (isNodalIso_refl C).1,
      fun j => congrArg C.mark (Subsingleton.elim (0 : Fin 1) j)⟩)
  | k + 1, x, C, hC, hx => by
    have hs : E.equiv g (k + 1) (forgetSmooth hforget (g := g) (n := k + 1) (by omega) x).1 =
        .mk (selectMarks C hC (Fin.castSucc_injective (k + 1)) (by omega)) := by
      rw [← E.forget_eq g (k + 1) (by omega) C hC, ← hx, Homeomorph.symm_apply_apply]
      rfl
    exact equiv_forgetToOne hg k _ _ (by exact hC) hs

/-- **Forgetting all marks but one lifts to keeping the vector at that mark.** -/
theorem markMap_framedProj (hg : 1 ≤ g) {k : ℕ}
    (hc : Continuous (FramedModuli.forget (g := g) (n := k + 1)))
    (hc₁ : Continuous (FramedModuli.forget (g := g) (n := 1))) (i : Fin (k + 1))
    (a : FramedModuli g (k + 1)) :
    markMap hforget hrelabel hg i (E.framedProj hc a) =
      E.framedProj hc₁
        (FramedModuli.select (injective_of_subsingleton fun _ : Fin 1 => i) (by omega) a) := by
  induction a using Quotient.inductionOn with | h X => ?_
  refine Subtype.ext ((E.equiv g 1).injective ?_)
  refine (E.equiv_forgetToOne hforget hg k _
    (selectMarks X.curve X.nodes_eq (Equiv.swap 0 i).symm.injective (by omega)) X.nodes_eq ?_).trans
      (Eq.trans ?_ ((E.equiv g 1).apply_symm_apply _).symm)
  · exact E.relabel_eq g (k + 1) (by omega) _ X.curve X.nodes_eq
  · exact mk_eq_mk_iff.2 ⟨biholRefl _, (isNodalIso_refl X.curve).1, fun _ =>
      congrArg X.curve.mark (((Equiv.symm_swap 0 i).symm ▸ Equiv.swap_apply_left 0 i :
        (Equiv.swap 0 i).symm 0 = i)).symm⟩

include hforget hrelabel in
/-- **The classes `κ` and `ψ` generate the cohomology of the smooth points freely** when the
classes `κ` do so on framed curves, which form torus quotients. -/
theorem isFreelyGeneratedAt (hg : 1 ≤ g) (k : ℕ) [PathConnectedSpace
      ((M.toModularGluingData.boundary g 1)ᶜ : Set (M.space g 1))]
    [ContinuousSMul (Fin (k + 1) → ℂˣ) (FramedModuli g (k + 1))]
    [ContinuousSMul (Fin 1 → ℂˣ) (FramedModuli g 1)]
    {hc : Continuous (FramedModuli.forget (g := g) (n := k + 1))}
    {hc₁ : Continuous (FramedModuli.forget (g := g) (n := 1))}
    (hp : IsTorusQuotient (ι := Fin (k + 1)) (E.framedProj hc))
    (hp₁ : IsTorusQuotient (ι := Fin 1) (E.framedProj hc₁))
    (hpsi : ∀ g n (h : 2 < 2 * g + n) (a : Fin n),
      ComplexCohomology.pullback (smoothInclusion M g (n + 1))
          (ComplexCohomology.pullback (M.forget h) (M.psiClass a)) =
        ComplexCohomology.pullback (smoothInclusion M g (n + 1)) (M.psiClass a.castSucc))
    (hF : PsiGluingFacts M)
    (hψ0 : singularCohomologyB.map ℂ ℂ 2 (E.framedProj hc₁) (smoothPsi M g 1 0) = 0)
    (hψ : smoothPsi M g 1 0 ≠ 0) {K : ℕ}
    (hκ : ∀ q ≤ K, IsFreelyGeneratedAt ℂ _ even_kappaWeight
      (fun i => singularCohomologyB.map ℂ ℂ _ (E.framedProj hc)
        (smoothKappa M g (k + 1) i)) q) :
    ∀ q ≤ K, IsFreelyGeneratedAt ℂ (sumWeight (Fin (k + 1)) _)
      (even_sumWeight (hwt := even_kappaWeight) (Fin (k + 1)))
      (sumClasses (smoothKappa M g (k + 1)) (smoothPsi M g (k + 1))) q := by
  have := small_moduli (g := g) (n := k + 1) (by omega)
  have := small_moduli (g := g) (n := 1) (by omega)
  have := FramedModuli.small (g := g) (n := k + 1)
  have := FramedModuli.small (g := g) (n := 1)
  exact isFreelyGeneratedAt_smooth hp hp₁ (markMap hforget hrelabel hg)
    (fun i => FramedModuli.select (injective_of_subsingleton fun _ : Fin 1 => i) (by omega))
    (fun i t a => FramedModuli.select_smul _ _ t a)
    (fun i a => E.markMap_framedProj hforget hrelabel hg hc hc₁ i a)
    (map_markMap_smoothPsi hforget hrelabel hpsi hF hg) hψ0 hψ hκ

end SmoothModel

end StableMappingClass.Recon
