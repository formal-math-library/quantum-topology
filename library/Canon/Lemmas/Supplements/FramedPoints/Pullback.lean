import Canon.Lemmas.Bordism.Higher.Reparametrize

/-!
# Pulling objects of the bordism categories back along maps of boxes

An object of the `n`-dimensional bordisms cut in `n` directions has one interval in each direction,
so it lies over its box without folds.  Along a smooth family of maps to this box it can be pulled
back to a family of objects.

## Main results

* `Supplements.FramedPoints.exists_pullback`: the family.
-/

open scoped ContDiff

namespace Supplements.FramedPoints

open HigherBord

variable {r n m : ℕ}

/-- The map of ambient spaces over a family `φ` of maps of boxes. -/
def boxMap (r : ℕ) (φ : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → Fin n → ℝ) (e : Ambient r n m) :
    Ambient r n 0 :=
  (e.1, φ e.2, fun _ => ∑ i, e.2.2 i)

/-- It is smooth. -/
theorem contDiff_boxMap {φ : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → Fin n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (boxMap r φ) :=
  contDiff_fst.prodMk ((hφ.comp contDiff_snd).prodMk (contDiff_pi.2 fun _ => by fun_prop))

/-- Its derivative. -/
theorem fderiv_boxMap {φ : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → Fin n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x e : Ambient r n m) :
    fderiv ℝ (boxMap r φ) x e = (e.1, fderiv ℝ φ x.2 e.2, fun _ => ∑ i, e.2.2 i) := by
  let S : Ambient r n m →L[ℝ] Fin 1 → ℝ := ContinuousLinearMap.pi fun _ =>
    ∑ i, (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))
  have hS : ∀ e, S e = fun _ => ∑ i, e.2.2 i := fun e => funext fun _ => by simp [S]
  have h : HasFDerivAt (boxMap r φ) ((ContinuousLinearMap.fst ℝ _ _).prod
      (((fderiv ℝ φ x.2).comp (ContinuousLinearMap.snd ℝ _ _)).prod S)) x := by
    refine hasFDerivAt_fst.prodMk (((hφ.differentiable (by simp) x.2).hasFDerivAt.comp x
      hasFDerivAt_snd).prodMk ?_)
    exact (funext hS : ⇑S = _) ▸ S.hasFDerivAt
  rw [h.fderiv]
  exact Prod.ext rfl (Prod.ext rfl (hS e))

/-- The preimage of an object is submersed onto all coordinates of the box and the simplex. -/
theorem isSubmersiveOnAt_boxMap [NeZero n] (σ : PBordSimplex r n n (fun _ => 0) 0)
    {φ : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → Fin n → ℝ} (hφ : ContDiff ℝ ∞ φ) {x : Ambient r n m}
    (hx : boxMap r φ x ∈ Total.toAmbient '' σ.M) {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : Ambient r n m →ₗ[ℝ] G} {T : Submodule ℝ G} (hp : ∀ e, e.2.2 ∈ simplexDirection m → p e ∈ T)
    (hT : ∀ w ∈ T, ∃ t, ∃ s ∈ simplexDirection m, ∀ u, p (u, t, s) = w) :
    IsSubmersiveOnAt (n + m) (boxMap r φ ⁻¹' (Total.toAmbient '' σ.M)) p T x := by
  obtain ⟨y, hy, hyx⟩ := hx
  have h := σ.cut_submersive 0 0 y hy (σ.subset_box y hy 0).1.le (σ.subset_box y hy 0).2.le
  rw [hyx] at h
  have key : ∀ K : Submodule ℝ (Ambient r n 0), (∀ w ∈ Submodule.prod ⊤ (simplexDirection 0),
      ∃ e ∈ K, cutProj r n 0 0 e = w) → ∀ t, ∃ u, ((u, t, 0) : Ambient r n 0) ∈ K := by
    intro K hK t
    obtain ⟨e, he, h1⟩ := hK (fun j => t j.1, 0) ⟨trivial, zero_mem _⟩
    refine ⟨e.1, ?_⟩
    convert he using 1
    exact Prod.ext rfl (Prod.ext (funext fun j => (congrFun (congrArg Prod.fst h1)
      ⟨j, Fin.zero_le j⟩).symm) (congrArg Prod.snd h1).symm)
  refine IsSubmersiveOnAt.preimage_contDiff (contDiff_boxMap hφ)
    (by rw [finrank_ambient, finrank_ambient]; omega) h (fun K hK y => ?_) (fun K hK w hw => ?_)
    fun e he => hp e ?_
  · let s : Fin (m + 1) → ℝ := Pi.single 0 (y.2.2 0)
    obtain ⟨u, hu⟩ := key K hK (y.2.1 - fderiv ℝ φ x.2 (0, s))
    refine ⟨(y.1 - u, 0, s), _, hu, ?_⟩
    rw [fderiv_boxMap hφ]
    refine Prod.ext (by simp) (Prod.ext (by simp) (funext fun i => ?_))
    rw [Fin.fin_one_eq_zero i]
    simp [s]
  · obtain ⟨t, s, hs, hw⟩ := hT w hw
    obtain ⟨u, hu⟩ := key K hK (fderiv ℝ φ x.2 (t, s))
    refine ⟨(u, t, s), ?_, hw u⟩
    rw [fderiv_boxMap hφ]
    convert hu using 3
    exact funext fun _ => (mem_simplexDirection s).1 hs
  · rw [fderiv_boxMap hφ] at he
    have h1 := (mem_simplexDirection _).1 he.2
    rw [mem_simplexDirection]
    simpa [cutProj] using h1

/-- **Pulling an object back** along a smooth family of maps of boxes to its box. -/
theorem exists_pullback [NeZero n] (σ : PBordSimplex r n n (fun _ => 0) 0)
    (J : Fin n → IntSimplex 0 m) {φ : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → Fin n → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hbox : ∀ q ∈ boxFamily J, (φ (q.1, q.2.1), ExtSimplex.vertex 0) ∈ boxFamily σ.I) :
    ∃ τ : PBordSimplex r n n (fun _ => 0) m, τ.I = J ∧ τ.M =
      {x | x.2 ∈ boxFamily J ∧ (x.1, φ (x.2.1, x.2.2.1), ExtSimplex.vertex 0) ∈ σ.M} := by
  let Φ : Total r n m → Total r n 0 := fun x =>
    (x.1, φ (x.2.1, x.2.2.1), ExtSimplex.vertex 0)
  have hΦc : Continuous Φ := by
    refine continuous_fst.prodMk (Continuous.prodMk (hφ.continuous.comp ?_) continuous_const)
    exact (continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hΦ : ∀ x, (Φ x).toAmbient = boxMap r φ x.toAmbient := fun x =>
    Prod.ext rfl (Prod.ext rfl (funext fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact (Fin.sum_univ_one _).symm.trans ((ExtSimplex.vertex 0).2.trans x.2.2.2.symm)))
  let M : Set (Total r n m) := {x | x.2 ∈ boxFamily J ∧ Φ x ∈ σ.M}
  obtain ⟨W, hW, hWJ⟩ := exists_isOpen_ambient_box r J
  have himg : boxMap r φ ⁻¹' (Total.toAmbient '' σ.M) ∩ W = Total.toAmbient '' M ∩ W := by
    ext e
    constructor
    · rintro ⟨⟨y, hy, hye⟩, heW⟩
      have hs : ∑ i, e.2.2 i = 1 := by
        refine (congrFun (congrArg (fun z : Ambient r n 0 => z.2.2) hye) 0).symm.trans ?_
        exact (Fin.sum_univ_one _).symm.trans y.2.2.2
      let x : Total r n m := (e.1, e.2.1, ⟨e.2.2, hs⟩)
      refine ⟨⟨x, ⟨(hWJ x).1 heW, ?_⟩, rfl⟩, heW⟩
      have : Φ x = y := Total.toAmbient_injective ((hΦ x).trans hye.symm)
      exact this ▸ hy
    · rintro ⟨⟨x, hx, rfl⟩, heW⟩
      exact ⟨⟨Φ x, hx.2, hΦ x⟩, heW⟩
  have hb : Bornology.IsBounded (Prod.fst '' M) := σ.isBounded.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Φ x, hx.2, rfl⟩)
  have hc : ∀ x ∈ closure M, x.2 ∈ boxFamily J → x ∈ M := fun x hx hxJ => ⟨hxJ,
    σ.isClosed _ (hΦc.closure_preimage_subset σ.M (closure_mono (fun _ h => h.2) hx)) (hbox _ hxJ)⟩
  have hsub : ∀ x ∈ M, ∀ {G : Type} [AddCommGroup G] [Module ℝ G] {p : Ambient r n m →ₗ[ℝ] G}
      {T : Submodule ℝ G}, (∀ e, e.2.2 ∈ simplexDirection m → p e ∈ T) →
      (∀ w ∈ T, ∃ t, ∃ s ∈ simplexDirection m, ∀ u, p (u, t, s) = w) →
      IsSubmersiveOnAt (n + m) (Total.toAmbient '' M) p T x.toAmbient := fun x hx _ _ _ _ _ hp hT =>
    (isSubmersiveOnAt_boxMap σ hφ ⟨Φ x, hx.2, hΦ x⟩ hp hT).congr_inter hW ((hWJ x).2 hx.1) himg
  exact ⟨{
    I := J
    M := M
    subset_box := fun x hx => hx.1
    isBounded := hb
    isClosed := hc
    proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hb hc hK hKc
    submersion := fun x hx => hsub x hx (fun _ h => h) fun w hw => ⟨0, w, hw, fun _ => rfl⟩
    cut_submersive := fun i _ x hx _ _ => hsub x hx (fun _ h => ⟨trivial, h⟩) fun w hw =>
      ⟨fun j => if h : i ≤ j then w.1 ⟨j, h⟩ else 0, w.2, hw.2, fun _ =>
        Prod.ext (funext fun j => dif_pos j.2) rfl⟩ }, rfl, rfl⟩

end Supplements.FramedPoints
