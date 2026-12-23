/-
Intersection numbers are invariant when both maps move.
-/
import Canon.Lemmas.Published5.Coincidence.Isotopy

/-!
# Homotopies of two maps

The pairs of two maps `f : A → N` and `g : B → N` with `f a = g b` are the pairs of the map
`(a, b) ↦ (g b, f a)` with the diagonal of `N × N`, and the signs agree up to a factor that depends
on the dimensions alone.  Hence the intersection number of `f` and `g` does not change in homotopies
of both maps, as long as all pairs lie in a compact set.

## Main results

* `ComparisonTheorems.Walker.intersectionNumber_diagonal`
* `ComparisonTheorems.Walker.intersectionNumber_eq_of_homotopies`
-/

open scoped Manifold ContDiff Topology
open Module Function Set Manifold Published5

noncomputable section

namespace ComparisonTheorems.Walker

section Linear

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open scoped Classical in
/-- The map `(u, w) ↦ (γ u + w, γ u + w + D u)` carries the product of `wE` and `w₁` to that of `w₁`
and `w₂`, up to the sign `(-1) ^ dim E`, exactly when `D` carries `wE` to `w₂`. -/
theorem ite_congr_diagonal (D : E ≃ₗ[ℝ] V) (γ : E →ₗ[ℝ] V) (T : (E × V) ≃ₗ[ℝ] V × V)
    (hT : ∀ u w, T (u, w) = (γ u + w, γ u + w + D u))
    (wE : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (w₁ w₂ : _root_.Orientation ℝ V (Fin (finrank ℝ V))) :
    (if _root_.Orientation.congr T (_root_.Orientation.prod wE w₁) = _root_.Orientation.prod w₁ w₂
      then (1 : ℤ) else -1) =
      (-1) ^ (finrank ℝ E * finrank ℝ E) *
        if _root_.Orientation.congr D wE = w₂ then 1 else -1 := by
  let L : (V × E) ≃ₗ[ℝ] V × V := ((LinearEquiv.refl ℝ V).prodCongr D).trans
    ((LinearEquiv.refl ℝ V).skewProd (LinearEquiv.refl ℝ V) LinearMap.id)
  have hL : _root_.Orientation.congr L
      (_root_.Orientation.prod w₁ (_root_.Orientation.congr D.symm w₂)) =
      _root_.Orientation.prod w₁ w₂ := by
    rw [_root_.Orientation.congr_trans_apply, _root_.Orientation.congr_prodCongr_prod,
      congr_skewProd_refl, _root_.Orientation.congr_refl_apply,
      _root_.Orientation.congr_apply_symm_apply]
  rw [ite_congr_graph (LinearEquiv.refl ℝ E) γ L T (fun u w => ?_) hL]
  · refine congrArg₂ (· * ·) (congrArg (fun n => (-1 : ℤ) ^ (finrank ℝ E * n)) D.finrank_eq.symm)
      (if_congr ?_ rfl rfl)
    rw [_root_.Orientation.congr_refl_apply]
    constructor
    · intro h
      rw [h, _root_.Orientation.congr_apply_symm_apply]
    · intro h
      rw [← h, ← _root_.Orientation.congr_trans_apply, LinearEquiv.self_trans_symm,
        _root_.Orientation.congr_refl_apply]
  · rw [hT]
    simp [L, LinearEquiv.skewProd_apply, add_comm]

end Linear

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oX : Manifold.Orientation IX X} {oN : Manifold.Orientation IN N}

omit [FiniteDimensional ℝ EX] [IsManifold IX ∞ X] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- The sum of the differentials of a pair of maps and of the diagonal. -/
theorem sumDeriv_diagonal {f g : X → N} {x : X} {df dg : EX →L[ℝ] EN}
    (hf : HasMFDerivAt IX IN f x df) (hg : HasMFDerivAt IX IN g x dg) (c : N) (u : EX) (w : EN) :
    sumDeriv IX IN (IN.prod IN) (fun y => (f y, g y)) (fun c => (c, c)) x c (u, w) =
      (df u + w, dg u + w) := by
  have h1 : (show EN × EN from mfderiv IX (IN.prod IN) (fun y => (f y, g y)) x u) =
      (df u, dg u) := DFunLike.congr_fun (hf.prodMk hg).mfderiv u
  have h2 : (show EN × EN from mfderiv IN (IN.prod IN) (fun c : N => (c, c)) c w) = (w, w) :=
    DFunLike.congr_fun ((hasMFDerivAt_id c).prodMk (hasMFDerivAt_id c)).mfderiv w
  exact (sumDeriv_apply _ _ _ _ _ _).trans (congrArg₂ (· + ·) h1 h2)

/-- The sign of a pair of points for a pair of maps and the diagonal is that of the coincidence. -/
theorem intersectionSign_diagonal {f g : X → N} {x : X} {df dg : EX →L[ℝ] EN}
    (hf : HasMFDerivAt IX IN f x df) (hg : HasMFDerivAt IX IN g x dg) :
    intersectionSign oX oN (oN.prod oN) (fun y => (f y, g y)) (fun c => (c, c)) x (f x) =
      coincidenceSign oX oN g f x := by
  classical
  have hs : ∀ u w, sumDeriv IX IN (IN.prod IN) (fun y => (f y, g y)) (fun c => (c, c)) x (f x)
      (u, w) = (df u + w, dg u + w) := sumDeriv_diagonal hf hg _
  by_cases h : g x = f x ∧ Bijective (dg - df)
  · let D : EX ≃ₗ[ℝ] EN := LinearEquiv.ofBijective (dg - df : EX →L[ℝ] EN).toLinearMap h.2
    have hD : ∀ u, D u = dg u - df u := fun u => rfl
    have hsT : ∀ u w, sumDeriv IX IN (IN.prod IN) (fun y => (f y, g y)) (fun c => (c, c)) x (f x)
        (u, w) = (df u + w, df u + w + D u) := fun u w => by
      rw [hs, hD]
      exact Prod.ext rfl (by simp only; abel)
    have hb : Bijective
        (sumDeriv IX IN (IN.prod IN) (fun y => (f y, g y)) (fun c => (c, c)) x (f x)) := by
      let T : (EX × EN) ≃ₗ[ℝ] EN × EN := ((LinearEquiv.refl ℝ EX).skewProd (LinearEquiv.refl ℝ EN)
        (df : EX →ₗ[ℝ] EN)).trans ((LinearEquiv.prodComm ℝ EX EN).trans
          (((LinearEquiv.refl ℝ EN).prodCongr D).trans
            ((LinearEquiv.refl ℝ EN).skewProd (LinearEquiv.refl ℝ EN) LinearMap.id)))
      have hT : ∀ u w, T (u, w) = (df u + w, df u + w + D u) := fun u w => by
        simp [T, LinearEquiv.skewProd_apply, add_comm]
      rw [show ⇑(sumDeriv IX IN (IN.prod IN) (fun y => (f y, g y)) (fun c => (c, c)) x (f x)) = T
        from funext fun p => (hsT p.1 p.2).trans (hT p.1 p.2).symm]
      exact T.bijective
    rw [coincidenceSign_eq hg hf h.1 D hD]
    unfold intersectionSign
    rw [dif_pos ⟨Prod.ext rfl h.1, hb⟩]
    exact ite_congr_diagonal D (df : EX →ₗ[ℝ] EN) (LinearEquiv.ofBijective _ hb) hsT _ _ _
  · rw [show coincidenceSign oX oN g f x = 0 from
      by_contra fun h' => h ((coincidenceSign_ne_zero_iff hg hf).1 h')]
    by_contra h'
    obtain ⟨h1, h2⟩ := intersectionSign_ne_zero_iff.1 h'
    refine h ⟨congrArg Prod.snd h1, (injective_iff_map_eq_zero _).2 fun u hu => ?_, fun y => ?_⟩
    · have h0 : sumDeriv IX IN (IN.prod IN) (fun y => (f y, g y)) (fun c => (c, c)) x (f x)
          (u, -df u) = 0 := by
        rw [hs]
        exact Prod.ext (add_neg_cancel _) ((sub_eq_add_neg _ _).symm.trans hu)
      exact congrArg Prod.fst ((injective_iff_map_eq_zero _).1 h2.1 _ h0)
    · obtain ⟨⟨u, w⟩, hu⟩ := h2.2 ((0 : EN), y)
      rw [hs] at hu
      have h3 : df u + w = 0 := congrArg Prod.fst hu
      have h4 : dg u + w = y := congrArg Prod.snd hu
      refine ⟨u, ?_⟩
      change dg u - df u = y
      rw [← h4, eq_neg_of_add_eq_zero_right h3, sub_eq_add_neg]

section TwoMaps

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B} {f : A → N} {g : B → N}

/-- The sign of a pair of points for two maps is, up to a sign that depends on the dimensions alone,
that of the pair for the product map and the diagonal. -/
theorem intersectionSign_prod_diagonal {p : A × B} (hf : MDifferentiableAt IA IN f p.1)
    (hg : MDifferentiableAt IB IN g p.2) :
    intersectionSign (oA.prod oB) oN (oN.prod oN) (fun p : A × B => (g p.2, f p.1))
        (fun c => (c, c)) p (g p.2) =
      (-1) ^ (finrank ℝ (EA × EB) * finrank ℝ (EA × EB) + finrank ℝ EB) *
        intersectionSign oA oB oN f g p.1 p.2 :=
  (intersectionSign_diagonal (hg.hasMFDerivAt.comp p (hasMFDerivAt_snd p))
    (hf.hasMFDerivAt.comp p (hasMFDerivAt_fst p))).trans (coincidenceSign_prod hf hg)

/-- **The intersection number of two maps is one with the diagonal**, up to a sign that depends on
the dimensions alone. -/
theorem intersectionNumber_diagonal (hf : MDifferentiable IA IN f) (hg : MDifferentiable IB IN g) :
    intersectionNumber (oA.prod oB) oN (oN.prod oN) (fun p : A × B => (g p.2, f p.1))
        (fun c => (c, c)) =
      (-1) ^ (finrank ℝ (EA × EB) * finrank ℝ (EA × EB) + finrank ℝ EB) *
        intersectionNumber oA oB oN f g := by
  unfold intersectionNumber
  rw [mul_finsum, ← finsum_mem_univ,
    ← finsum_congr fun p : A × B => intersectionSign_prod_diagonal (hf p.1) (hg p.2)]
  refine Eq.trans (finsum_mem_inter_support_eq' _ _ (range fun p : A × B => (p, g p.2))
    fun q hq => ⟨fun _ => ⟨q.1, ?_⟩, fun _ => trivial⟩) (finsum_mem_range fun p q h => ?_)
  · exact Prod.ext rfl (congrArg Prod.fst (intersectionSign_ne_zero_iff.1 hq).1)
  · exact congrArg Prod.fst h

/-- **Intersection numbers are invariant under homotopies of both maps** whose pairs lie in one
compact set. -/
theorem intersectionNumber_eq_of_homotopies [IA.Boundaryless] [IB.Boundaryless] [IN.Boundaryless]
    [T2Space A] [T2Space B] [T2Space N] (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    {F : ℝ × A → N} {G : ℝ × B → N} (hF : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ F)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod IB) IN ∞ G) {K : Set (A × B)} (hK : IsCompact K)
    (hFG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, F (t, a) = G (t, b) → (a, b) ∈ K)
    (h₀ : Transverse IA IB IN (fun a => F (0, a)) fun b => G (0, b))
    (h₁ : Transverse IA IB IN (fun a => F (1, a)) fun b => G (1, b)) :
    intersectionNumber oA oB oN (fun a => F (0, a)) (fun b => G (0, b)) =
      intersectionNumber oA oB oN (fun a => F (1, a)) fun b => G (1, b) := by
  have hFt : ∀ t, ContMDiff IA IN ∞ fun a => F (t, a) := fun t =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hGt : ∀ t, ContMDiff IB IN ∞ fun b => G (t, b) := fun t =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have htr : ∀ t, Transverse IA IB IN (fun a => F (t, a)) (fun b => G (t, b)) →
      Transverse (IA.prod IB) IN (IN.prod IN) (fun p : A × B => (G (t, p.2), F (t, p.1)))
        fun c => (c, c) := by
    intro t ht p c he
    obtain rfl : G (t, p.2) = c := congrArg Prod.fst he
    have he' : F (t, p.1) = G (t, p.2) := congrArg Prod.snd he
    refine (surjective_sumDeriv_iff_intersectionSign_ne_zero (oA.prod oB) oN (oN.prod oN)
      (by simp [hdim]) he).2 ?_
    rw [intersectionSign_prod_diagonal ((hFt t).mdifferentiableAt (by simp))
      ((hGt t).mdifferentiableAt (by simp))]
    exact mul_ne_zero (pow_ne_zero _ (by simp))
      ((surjective_sumDeriv_iff_intersectionSign_ne_zero oA oB oN hdim he').1 (ht _ _ he'))
  have key := Published5.intersectionNumber_eq_of_homotopy (oA := oA.prod oB) (oB := oN)
    (oN := oN.prod oN) (g := fun c : N => (c, c))
    (H := fun z : ℝ × A × B => (G (z.1, z.2.2), F (z.1, z.2.1))) (by simp [hdim])
    ((hG.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))).prodMk
      (hF.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))))
    (contMDiff_id.prodMk contMDiff_id)
    (K := K ×ˢ (F '' (Icc (0 : ℝ) 1 ×ˢ (Prod.fst '' K))))
    (hK.prod ((isCompact_Icc.prod (hK.image continuous_fst)).image hF.continuous))
    (fun t ht p c he => ?_) (htr 0 h₀) (htr 1 h₁)
  · rw [intersectionNumber_diagonal ((hFt 0).mdifferentiable (by simp))
      ((hGt 0).mdifferentiable (by simp)), intersectionNumber_diagonal
      ((hFt 1).mdifferentiable (by simp)) ((hGt 1).mdifferentiable (by simp))] at key
    exact mul_left_cancel₀ (pow_ne_zero _ (by simp)) key
  · obtain rfl : G (t, p.2) = c := congrArg Prod.fst he
    have he' : F (t, p.1) = G (t, p.2) := congrArg Prod.snd he
    exact ⟨hFG t ht _ _ he', (t, p.1), ⟨ht, p, hFG t ht _ _ he', rfl⟩, he'⟩

end TwoMaps

end ComparisonTheorems.Walker
