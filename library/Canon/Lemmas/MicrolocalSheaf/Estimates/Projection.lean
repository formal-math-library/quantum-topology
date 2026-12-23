/-
Micro-support of inverse images along linear projections and of their cuts by functions without
critical points along the fibres.
-/
import Canon.Lemmas.MicrolocalSheaf.Estimates.CutGraph
import Canon.Lemmas.MicrolocalSheaf.Estimates.CutLocal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Inverse images along projections

For `F` on `N` a covector of `N × V` in the micro-support of the inverse image of `F` is the
pull-back of one of `F`. If the inverse image is cut to the open set where a function `ρ` is
negative, whose differential along `V` has no zeros on the zero set of `ρ`, a nonnegative multiple
of `dρ` may be added on the zero set; for the cut to `ρ ≤ 0` a nonpositive one.

## Main results

* `MicrolocalSheaf.microSupport_inverseImage_fst_subset`.
* `MicrolocalSheaf.microSupport_cutClosed_inverseImage_fst_subset`,
  `MicrolocalSheaf.microSupport_cutOpen_inverseImage_fst_subset`.
-/

universe w u

open CategoryTheory Limits Pretriangulated TopologicalSpace Set Topology
open TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {N : Type u} [NormedAddCommGroup N] [NormedSpace ℝ N]
  [FiniteDimensional ℝ N]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- Along a linear isomorphism micro-supports are transported by its inverse. -/
theorem mem_microSupport_linearEquiv_iff {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (Φ : E ≃L[ℝ] E') (F : DPlus k (TopCat.of E')) (x : E) (ξ : E →L[ℝ] ℝ) :
    (modelCovectorHomeomorph E).symm (x, ξ) ∈ microSupport 𝓘(ℝ, E) (DerivedCategory.Plus.ι.obj
        ((inverseImagePlus k (TopCat.ofHom (Φ : C(E, E')))).obj F)) ↔
      (modelCovectorHomeomorph E').symm (Φ x, ξ.comp (Φ.symm : E' →L[ℝ] E)) ∈
        microSupport 𝓘(ℝ, E') (DerivedCategory.Plus.ι.obj F) := by
  have h := mem_microSupport_inverseImagePlus_iff (g := (Φ : C(E, E')))
    Φ.toHomeomorph.isOpenEmbedding Φ.contDiff (r := Φ.symm) Φ.symm.contDiff.contDiffOn
    Φ.symm_apply_apply F x ξ
  rw [Φ.symm.fderiv] at h
  exact h

omit [FiniteDimensional ℝ N] in
/-- A line complementary to the kernel of a functional splits it off the second factor. -/
theorem exists_splitting {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : V →L[ℝ] ℝ)
    {e : V} (he : l e = 1) :
    ∃ Φ : ((N × l.ker) × ℝ) ≃L[ℝ] N × V, ∀ z, Φ z = (z.1.1, (z.1.2 : V) + z.2 • e) := by
  have hr : Function.RightInverse (ContinuousLinearMap.toSpanSingleton ℝ e) l := fun t => by
    simp [he]
  refine ⟨(ContinuousLinearEquiv.prodAssoc ℝ N l.ker ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ N).prodCongr ((ContinuousLinearEquiv.prodComm ℝ l.ker ℝ).trans
      (ContinuousLinearEquiv.equivOfRightInverse l _ hr).symm)), fun z => ?_⟩
  refine Prod.ext rfl ?_
  change (z.2 • e) + (z.1.2 : V) = _
  exact add_comm _ _

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable (N V) in
/-- The projection to the first factor, as a map of spaces. -/
abbrev fstProj : TopCat.of (N × V) ⟶ TopCat.of N := TopCat.ofHom ContinuousMap.fst

/-- The inverse image along the projection, seen through a splitting, is one along the line. -/
def splittingIso {l : V →L[ℝ] ℝ} {e : V} (Φ : ((N × l.ker) × ℝ) ≃L[ℝ] N × V)
    (hΦ : ∀ z, Φ z = (z.1.1, (z.1.2 : V) + z.2 • e)) (F : DPlus k (TopCat.of N)) :
    (inverseImagePlus k (TopCat.ofHom (Φ : C((N × l.ker) × ℝ, N × V)))).obj
        ((inverseImagePlus k (fstProj N V)).obj F) ≅
      (inverseImagePlus k (lineProj (N × l.ker))).obj
        ((inverseImagePlus k (fstProj N l.ker)).obj F) :=
  (inverseImagePlusSquareIso (f := TopCat.ofHom (Φ : C((N × l.ker) × ℝ, N × V)))
    (g := fstProj N V) (f' := lineProj (N × l.ker)) (g' := fstProj N l.ker)
    (by ext z; exact congrArg Prod.fst (hΦ z))).app F

/-- A covector in the micro-support of an inverse image along a projection is the pull-back of one
of the sheaf. -/
theorem microSupport_inverseImage_fst {F : DPlus k (TopCat.of N)} {y : N × V}
    {η : N × V →L[ℝ] ℝ}
    (hq : (modelCovectorHomeomorph (N × V)).symm (y, η) ∈ microSupport 𝓘(ℝ, N × V)
      (DerivedCategory.Plus.ι.obj ((inverseImagePlus k (fstProj N V)).obj F))) :
    (modelCovectorHomeomorph N).symm (y.1, η.comp (ContinuousLinearMap.inl ℝ N V)) ∈
        microSupport 𝓘(ℝ, N) (DerivedCategory.Plus.ι.obj F) ∧
      ∀ v, η (0, v) = 0 := by
  induction hn : Module.finrank ℝ V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  subst hn
  by_cases hV : ∃ v : V, v ≠ 0
  · obtain ⟨v, hv⟩ := hV
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ hv
    let l : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
    let e : V := (l v)⁻¹ • v
    have he : l e = 1 := by simp [e, l, hf]
    obtain ⟨Φ, hΦ⟩ := exists_splitting (N := N) l he
    let z := Φ.symm y
    have h₁ := (mem_microSupport_linearEquiv_iff Φ ((inverseImagePlus k (fstProj N V)).obj F) z
      (η.comp (Φ : (N × l.ker) × ℝ →L[ℝ] N × V))).2 (by
        rw [show (Φ z, (η.comp (Φ : (N × l.ker) × ℝ →L[ℝ] N × V)).comp
          (Φ.symm : N × V →L[ℝ] (N × l.ker) × ℝ)) = (y, η) from
            Prod.ext (Φ.apply_symm_apply y) (ContinuousLinearMap.ext fun v => by simp)]
        exact hq)
    obtain ⟨h₂, h₃⟩ := microSupport_inverseImage_line _
      ((microSupport_congr (I := 𝓘(ℝ, (N × l.ker) × ℝ))
        (DerivedCategory.Plus.ι.mapIso (splittingIso Φ hΦ F))).subset h₁)
    have hlt : Module.finrank ℝ l.ker < Module.finrank ℝ V :=
      Submodule.finrank_lt fun h => by
        have : e ∈ (l : V →ₗ[ℝ] ℝ).ker := h ▸ Submodule.mem_top
        exact one_ne_zero (he.symm.trans this)
    obtain ⟨h₄, h₅⟩ := ih _ hlt h₂ rfl
    have hy : z.1.1 = y.1 := by
      rw [← congrArg Prod.fst (hΦ z), Φ.apply_symm_apply]
    refine ⟨?_, fun w => ?_⟩
    · rw [show (y.1, η.comp (ContinuousLinearMap.inl ℝ N V)) = (z.1.1,
          ((η.comp (Φ : (N × l.ker) × ℝ →L[ℝ] N × V)).comp
            (ContinuousLinearMap.inl ℝ (N × l.ker) ℝ)).comp
              (ContinuousLinearMap.inl ℝ N l.ker)) from
        Prod.ext hy.symm (ContinuousLinearMap.ext fun x => by simp [hΦ])]
      exact h₄
    · have h₆ : η (Φ ((0, 0), 1)) = 0 := h₃
      have h₇ : η (Φ ((0, ⟨w - l w • e, by simp [he]⟩), 0)) = 0 :=
        h₅ ⟨w - l w • e, by simp [he]⟩
      simp only [hΦ, zero_smul, add_zero, one_smul, ZeroMemClass.coe_zero, zero_add] at h₆ h₇
      rw [show ((0 : N), w) = (0, w - l w • e) + l w • (0, e) by simp, map_add, map_smul, h₆, h₇]
      simp
  · push Not at hV
    have : Subsingleton V := ⟨fun a b => (hV a).trans (hV b).symm⟩
    have : Unique V := uniqueOfSubsingleton 0
    have h := (mem_microSupport_inverseImagePlus_iff (g := (ContinuousMap.fst : C(N × V, N)))
      (Homeomorph.prodUnique N V).isOpenEmbedding contDiff_fst
      (r := fun x => (x, 0)) (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z => Prod.ext rfl (Subsingleton.elim _ _)) F y η).1 hq
    refine ⟨?_, fun v => by simp [hV v, Prod.mk_zero_zero]⟩
    rw [(show HasFDerivAt (fun x : N => (x, (0 : V))) (ContinuousLinearMap.inl ℝ N V) _ from
      (ContinuousLinearMap.inl ℝ N V).hasFDerivAt).fderiv] at h
    exact h

/-- A covector in the micro-support of an inverse image along a projection is the pull-back of one
of the sheaf. -/
theorem microSupport_inverseImage_fst_subset {F : DPlus k (TopCat.of N)}
    {q : Manifold.CotangentBundle 𝓘(ℝ, N × V) (N × V)}
    (hq : q ∈ microSupport 𝓘(ℝ, N × V)
      (DerivedCategory.Plus.ι.obj ((inverseImagePlus k (fstProj N V)).obj F))) :
    ∃ p ∈ microSupport 𝓘(ℝ, N) (DerivedCategory.Plus.ι.obj F), p.proj = q.proj.1 ∧
      (q.2 : N × V →L[ℝ] ℝ) = (p.2 : N →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ N V) := by
  obtain ⟨h₁, h₂⟩ := microSupport_inverseImage_fst (y := q.proj) (η := q.2) hq
  refine ⟨_, h₁, rfl, ?_⟩
  have key : ∀ η : N × V →L[ℝ] ℝ, (∀ v, η (0, v) = 0) →
      η = (η.comp (ContinuousLinearMap.inl ℝ N V)).comp (ContinuousLinearMap.fst ℝ N V) :=
    fun η h => ContinuousLinearMap.ext fun v => by
      show η v = η (v.1, 0)
      conv_lhs => rw [show v = (v.1, 0) + (0, v.2) by simp, map_add, h, add_zero]
  exact key q.2 h₂

/-- The covectors in the micro-support of an inverse image cut to `ρ ≤ 0`. -/
theorem microSupport_cutClosed_inverseImage_fst_subset {F : DPlus k (TopCat.of N)}
    {ρ : N × V → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hρ0 : ∀ z, ρ z = 0 → (fderiv ℝ ρ z).comp (ContinuousLinearMap.inr ℝ N V) ≠ 0)
    {C : Closeds (TopCat.of (N × V))} (hC : ∀ z : N × V, z ∈ C ↔ ρ z ≤ 0)
    {q : Manifold.CotangentBundle 𝓘(ℝ, N × V) (N × V)}
    (hq : q ∈ microSupport 𝓘(ℝ, N × V) (DerivedCategory.Plus.ι.obj
      ((cutClosedPlus k C).obj ((inverseImagePlus k (fstProj N V)).obj F)))) :
    ∃ p ∈ microSupport 𝓘(ℝ, N) (DerivedCategory.Plus.ι.obj F), p.proj = q.proj.1 ∧
      ∃ a ≤ (0 : ℝ), (a = 0 ∨ ρ q.proj = 0) ∧ (q.2 : N × V →L[ℝ] ℝ) =
        (p.2 : N →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ N V) + a • fderiv ℝ ρ q.proj := by
  let y : N × V := q.proj
  let η : N × V →L[ℝ] ℝ := q.2
  have hq' : (modelCovectorHomeomorph (N × V)).symm (y, η) ∈ microSupport 𝓘(ℝ, N × V)
      (DerivedCategory.Plus.ι.obj
        ((cutClosedPlus k C).obj ((inverseImagePlus k (fstProj N V)).obj F))) := hq
  rcases ((hC y).1 (mem_of_mem_microSupport_cutClosed hq')).lt_or_eq with hy | hy
  · have hint : y ∈ interior (C : Set (N × V)) :=
      interior_maximal (fun z hz => (hC z).2 (le_of_lt hz))
        (isOpen_lt hρ.continuous continuous_const) hy
    obtain ⟨p, hp, hp₁, hp₂⟩ := microSupport_inverseImage_fst_subset
      (mem_microSupport_of_mem_interior hq' hint)
    refine ⟨p, hp, hp₁, 0, le_rfl, Or.inl rfl, ?_⟩
    rw [zero_smul, add_zero]
    exact hp₂
  · set D := (fderiv ℝ ρ y).comp (ContinuousLinearMap.inr ℝ N V) with hD
    obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
      by_contra h
      push Not at h
      exact hρ0 y hy (ContinuousLinearMap.ext h)
    let e : V := (D v)⁻¹ • v
    have he : D e = 1 := by simp [e, hv]
    obtain ⟨Φ, hΦ⟩ := exists_splitting (N := N) D he
    let z := Φ.symm y
    let σ : (N × D.ker) × ℝ → ℝ := fun z => ρ (Φ z)
    have hσ : ContDiff ℝ 1 σ := hρ.comp Φ.contDiff
    have hdσ : fderiv ℝ σ z = (fderiv ℝ ρ y).comp (Φ : (N × D.ker) × ℝ →L[ℝ] N × V) := by
      have h : HasFDerivAt ρ (fderiv ℝ ρ y) (Φ z) := by
        rw [Φ.apply_symm_apply]
        exact (hρ.differentiable one_ne_zero y).hasFDerivAt
      exact (h.comp z Φ.hasFDerivAt).fderiv
    have hσ1 : fderiv ℝ σ z (0, 1) = 1 := by
      rw [hdσ]
      show fderiv ℝ ρ y (Φ (0, 1)) = 1
      rw [hΦ]
      simpa [hD] using he
    have h₁ := (mem_microSupport_linearEquiv_iff Φ
      ((cutClosedPlus k C).obj ((inverseImagePlus k (fstProj N V)).obj F)) z
      (η.comp (Φ : (N × D.ker) × ℝ →L[ℝ] N × V))).2 (by
        rw [show (Φ z, (η.comp (Φ : (N × D.ker) × ℝ →L[ℝ] N × V)).comp
          (Φ.symm : N × V →L[ℝ] (N × D.ker) × ℝ)) = (y, η) from
            Prod.ext (Φ.apply_symm_apply y) (ContinuousLinearMap.ext fun v => by simp)]
        exact hq')
    let iso := (cutClosedPlusPullbackIso
        (TopCat.ofHom (Φ : C((N × D.ker) × ℝ, N × V)) :
          TopCat.of ((N × D.ker) × ℝ) ⟶ TopCat.of (N × V)) C).app
        ((inverseImagePlus k (fstProj N V)).obj F) ≪≫
      (cutClosedPlus k _).mapIso (splittingIso Φ hΦ F)
    obtain ⟨ξ, hξ, a, ha, hηa⟩ := microSupport_cutClosed_of_transversal
      ((inverseImagePlus k (fstProj N D.ker)).obj F) hσ (fun w => hC (Φ w))
      (show σ z = 0 by simp only [σ, z, Φ.apply_symm_apply, hy]) (by rw [hσ1]; exact one_ne_zero)
      ((microSupport_congr (I := 𝓘(ℝ, (N × D.ker) × ℝ))
        (DerivedCategory.Plus.ι.mapIso iso)).subset h₁)
    obtain ⟨hξ₁, hξ₂⟩ := microSupport_inverseImage_fst hξ
    have hz : z.1.1 = y.1 := by
      rw [← congrArg Prod.fst (hΦ z), Φ.apply_symm_apply]
    refine ⟨_, hξ₁, hz, a, ha, Or.inr hy, ?_⟩
    show η = (ξ.comp (ContinuousLinearMap.inl ℝ N D.ker)).comp (ContinuousLinearMap.fst ℝ N V) +
      a • fderiv ℝ ρ y
    refine ContinuousLinearMap.ext fun v => ?_
    have hsplit : ξ (Φ.symm v).1 = ξ (v.1, 0) := by
      have h11 : (Φ.symm v).1.1 = v.1 := by
        rw [← congrArg Prod.fst (hΦ (Φ.symm v)), Φ.apply_symm_apply]
      rw [show (Φ.symm v).1 = (v.1, 0) + (0, (Φ.symm v).1.2) by simp [← h11], map_add, hξ₂,
        add_zero]
    have := DFunLike.congr_fun hηa (Φ.symm v)
    simpa [hdσ, hsplit] using this

/-- The covectors in the micro-support of an inverse image cut to `ρ < 0`. -/
theorem microSupport_cutOpen_inverseImage_fst_subset {F : DPlus k (TopCat.of N)}
    {ρ : N × V → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hρ0 : ∀ z, ρ z = 0 → (fderiv ℝ ρ z).comp (ContinuousLinearMap.inr ℝ N V) ≠ 0)
    {U : Opens (TopCat.of (N × V))} (hU : ∀ z : N × V, z ∈ U ↔ ρ z < 0)
    {q : Manifold.CotangentBundle 𝓘(ℝ, N × V) (N × V)}
    (hq : q ∈ microSupport 𝓘(ℝ, N × V) (DerivedCategory.Plus.ι.obj
      ((cutOpenPlus k U).obj ((inverseImagePlus k (fstProj N V)).obj F)))) :
    ∃ p ∈ microSupport 𝓘(ℝ, N) (DerivedCategory.Plus.ι.obj F), p.proj = q.proj.1 ∧
      ∃ a ≥ (0 : ℝ), (a = 0 ∨ ρ q.proj = 0) ∧ (q.2 : N × V →L[ℝ] ℝ) =
        (p.2 : N →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ N V) + a • fderiv ℝ ρ q.proj := by
  let C : Closeds (TopCat.of (N × V)) :=
    ⟨{z | -ρ z ≤ 0}, isClosed_le hρ.continuous.neg continuous_const⟩
  have hUC : ∀ z : N × V, z ∈ U ↔ z ∉ C := fun z => by
    show z ∈ U ↔ ¬(-ρ z ≤ 0)
    rw [hU, neg_nonpos, not_le]
  let G := (inverseImagePlus k (fstProj N V)).obj F
  have hT := DerivedCategory.Plus.ι.map_distinguished _ (cutTriangle_distinguished hUC G)
  rcases microSupport_obj₂_subset (I := 𝓘(ℝ, N × V)) (inv_rot_of_distTriang _ hT) hq with h | h
  · have h' : q ∈ microSupport 𝓘(ℝ, N × V)
        (DerivedCategory.Plus.ι.obj ((cutClosedPlus k C).obj G)) :=
      (microSupport_shift (I := 𝓘(ℝ, N × V)) (-1 : ℤ)).subset h
    have hd : ∀ z, fderiv ℝ (fun z => -ρ z) z = -fderiv ℝ ρ z := fun z => fderiv_neg
    obtain ⟨p, hp, hp₁, a, ha, ha0, hp₂⟩ := microSupport_cutClosed_inverseImage_fst_subset
      hρ.neg (fun z hz => by
        rw [hd, ContinuousLinearMap.neg_comp, neg_ne_zero]
        exact hρ0 z (neg_eq_zero.1 hz)) (C := C) (fun z => Iff.rfl) h'
    refine ⟨p, hp, hp₁, -a, neg_nonneg.2 ha, ?_, ?_⟩
    · exact ha0.imp (fun h => by rw [h, neg_zero]) fun h => neg_eq_zero.1 h
    · rw [hp₂, hd, smul_neg]
      exact congrArg _ (neg_smul a _).symm
  · have h' : q ∈ microSupport 𝓘(ℝ, N × V) (DerivedCategory.Plus.ι.obj G) :=
      (microSupport_congr (I := 𝓘(ℝ, N × V))
        (DerivedCategory.Plus.ι.mapIso ((Functor.mapDerivedPlusId _).app G))).subset h
    obtain ⟨p, hp, hp₁, hp₂⟩ := microSupport_inverseImage_fst_subset h'
    refine ⟨p, hp, hp₁, 0, le_rfl, Or.inl rfl, ?_⟩
    rw [zero_smul, add_zero]
    exact hp₂

end MicrolocalSheaf
