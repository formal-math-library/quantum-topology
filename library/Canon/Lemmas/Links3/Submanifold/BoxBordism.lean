/-
The conditions on a bordism embedded in a box, spelled out.
-/
import Canon.Bordism.Higher.BoxBordism
import Canon.Lemmas.Bordism.Higher.StructuredBoxBordism
import Canon.Lemmas.HigherFusion.GappedBoundary.LevelBordism
import Canon.Published3.Submanifold.Submersive

/-!
# Bordisms embedded in a box

A pair `(M, I)` is a bordism embedded in a box exactly when `I` consists of tuples of ordered closed
intervals and `M` is a submanifold in the box, bounded in the direction of `V`, closed and proper
over the box, and cut transversally over the intervals by the coordinates of the box.
-/

open HigherBord
open scoped ContDiff

namespace Published3.Submanifold

variable {r n d : ℕ} {k : Fin d → ℕ} {I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)}
  {M : Set ((Fin r → ℝ) × (Fin d → ℝ))}

/-- The derivative of the coordinates of the box from the `i`-th on. -/
theorem fderiv_coordinates (i : Fin d) (x v : (Fin r → ℝ) × (Fin d → ℝ)) :
    fderiv ℝ (fun (z : (Fin r → ℝ) × (Fin d → ℝ)) (m : Set.Ici i) => z.2 m) x v =
      fun m : Set.Ici i => v.2 m :=
  congrArg (· v) (ContinuousLinearMap.fderiv (x := x)
    (ContinuousLinearMap.pi fun m : Set.Ici i => (ContinuousLinearMap.proj (m : Fin d)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ))))

/-- The coordinates of the box cut a bordism embedded in a box transversally over its intervals. -/
theorem isCutTransversally_of_isBoxBordism (h : IsBoxBordism r n I M) :
    IsCutTransversally ⟨M, h.isSubmanifold⟩ Prod.snd I := by
  obtain ⟨σ, hI, hM⟩ := id h
  intro i j x h1 h2
  let y : Total r d 0 := (x.1.1, x.1.2, ExtSimplex.vertex 0)
  have hy : y ∈ σ.M := by
    rw [hM]
    exact x.2
  have hcut := σ.cut_submersive i j y hy
    ((congrFun (congrArg Prod.fst (hI i (ExtSimplex.vertex 0))) j).trans_le h1)
    (h2.trans_eq (congrFun (congrArg Prod.snd (hI i (ExtSimplex.vertex 0))) j).symm)
  have hmap := ((isSubmersiveOnAt_iff_map_tangentSpace
    (Set.mem_image_of_mem Total.toAmbient hy)).1 hcut).2
  refine ⟨by fun_prop, fun w => ?_⟩
  have hw : ((fun m : {m : Fin d // i ≤ m} => w ⟨m.1, m.2⟩, 0) :
      ({m : Fin d // i ≤ m} → ℝ) × (Fin (0 + 1) → ℝ)) ∈
        Submodule.prod ⊤ (simplexDirection 0) := ⟨trivial, zero_mem _⟩
  rw [← hmap] at hw
  obtain ⟨e, he, hew⟩ := hw
  have he0 : e.2.2 = 0 := congrArg Prod.snd hew
  have hvert : (e.1, e.2.1) ∈ verticalSpace σ.M y := by
    change (e.1, e.2.1, (0 : Fin 1 → ℝ)) ∈ tangentSpace (Total.toAmbient '' σ.M) y.toAmbient
    rw [← he0]
    exact he
  rw [σ.verticalSpace_eq_tangentSpace hM hy] at hvert
  exact ⟨_, hvert, (fderiv_coordinates i _ _).trans (funext fun m =>
    congrFun (congrArg Prod.fst hew) ⟨m.1, m.2⟩)⟩

/-- The equations of a submanifold of `ℝ^r × ℝ^d` and that of the one-point extended simplex are
local equations of the product. -/
theorem isLocalEquation_equation {c : ℕ} {F : (Fin r → ℝ) × (Fin d → ℝ) → Fin c → ℝ}
    {x : Total r d 0} (hF : IsLocalEquation M (x.1, x.2.1) F) :
    IsLocalEquation (Total.toAmbient '' {x : Total r d 0 | (x.1, x.2.1) ∈ M}) x.toAmbient
      (HigherFusion.LevelBordism.equation F) := by
  obtain ⟨hsm, hsurj, U, hU, hxU, heq⟩ := hF
  have hmem : ∀ z : (Fin r → ℝ) × (Fin d → ℝ), z ∈ U → (z ∈ M ↔ F z = 0) := fun z hz => by
    have h := Set.ext_iff.1 heq z
    simpa [hz] using h
  refine ⟨HigherFusion.LevelBordism.contDiff_equation hsm, fun y => ?_,
    {e : Ambient r d 0 | (e.1, e.2.1) ∈ U}, hU.preimage (by fun_prop), hxU, ?_⟩
  · obtain ⟨u, hu⟩ := hsurj (Fin.init y)
    refine ⟨(u.1, u.2, fun _ => y (Fin.last c)), ?_⟩
    rw [HigherFusion.LevelBordism.fderiv_equation hsm]
    refine (congrArg₂ Fin.snoc hu rfl).trans ?_
    exact Fin.snoc_init_self y
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine and_congr_left fun heU => ⟨?_, fun h1 => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      have h0 : F (y.1, y.2.1) = 0 := (hmem _ heU).1 hy
      have hsum : ∑ a : Fin (0 + 1), y.2.2.1 a = 1 := y.2.2.2
      rw [Fin.sum_univ_one] at hsum
      funext i
      cases i using Fin.lastCases with
      | last =>
        change Fin.snoc (α := fun _ => ℝ) (F (y.1, y.2.1)) (y.2.2.1 0 - 1) (Fin.last c) = 0
        rw [Fin.snoc_last, hsum, sub_self]
      | cast i =>
        change Fin.snoc (α := fun _ => ℝ) (F (y.1, y.2.1)) (y.2.2.1 0 - 1) i.castSucc = 0
        rw [Fin.snoc_castSucc, h0]
        rfl
    · have h0 : F (e.1, e.2.1) = 0 := funext fun i => by
        have := congrFun h1 i.castSucc
        rwa [HigherFusion.LevelBordism.equation, Fin.snoc_castSucc] at this
      have hs : e.2.2 0 - 1 = 0 := by
        have := congrFun h1 (Fin.last c)
        rwa [HigherFusion.LevelBordism.equation, Fin.snoc_last] at this
      exact ⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩), (hmem _ heU).2 h0, rfl⟩

/-- A pair `(M, I)` is a bordism embedded in a box exactly when `I` consists of tuples of ordered
closed intervals and `M` is a submanifold in the box, bounded in the direction of `V`, closed and
proper over the box, and cut transversally over the intervals by the coordinates of the box. -/
theorem isBoxBordism_iff (hM : IsSubmanifold n M) :
    IsBoxBordism r n I M ↔
      (∀ i, (∀ j, (I i).1 j < (I i).2 j) ∧ Monotone (I i).1 ∧ Monotone (I i).2) ∧
      (∀ x ∈ M, ∀ i, (I i).1 0 < x.2 i ∧ x.2 i < (I i).2 (Fin.last (k i))) ∧
      Bornology.IsBounded (Prod.fst '' M) ∧
      (∀ x ∈ closure M, (∀ i, (I i).1 0 < x.2 i ∧ x.2 i < (I i).2 (Fin.last (k i))) → x ∈ M) ∧
      (∀ K : Set (Fin d → ℝ), (∀ t ∈ K, ∀ i, (I i).1 0 < t i ∧ t i < (I i).2 (Fin.last (k i))) →
        IsCompact K → IsCompact (M ∩ Prod.snd ⁻¹' K)) ∧
      IsCutTransversally ⟨M, hM⟩ Prod.snd I := by
  constructor
  · intro h
    obtain ⟨σ, hI, hσ⟩ := id h
    have hmem : ∀ x, x ∈ M ↔ ((x.1, x.2, ExtSimplex.vertex 0) : Total r d 0) ∈ σ.M := fun x => by
      rw [hσ]
      rfl
    have hbox : ∀ t : Fin d → ℝ, (∀ i, (I i).1 0 < t i ∧ t i < (I i).2 (Fin.last (k i))) ↔
        (t, ExtSimplex.vertex 0) ∈ boxFamily σ.I := fun t =>
      forall_congr' fun i => by rw [← hI i (ExtSimplex.vertex 0)]
    refine ⟨fun i => ?_, fun x hx => (hbox _).2 (σ.subset_box _ ((hmem x).1 hx)), ?_,
      fun x hx hx' => ?_, fun K hK hKc => ?_, isCutTransversally_of_isBoxBordism h⟩
    · rw [← hI i (ExtSimplex.vertex 0)]
      exact ⟨fun j => (σ.I i).lt j _, fun _ _ hab => (σ.I i).a_mono _ _ hab _,
        fun _ _ hab => (σ.I i).b_mono _ _ hab _⟩
    · refine σ.isBounded.subset ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x.1, x.2, ExtSimplex.vertex 0), (hmem x).1 hx, rfl⟩
    · refine (hmem x).2 (σ.isClosed _ (map_mem_closure
        (f := fun y : (Fin r → ℝ) × (Fin d → ℝ) =>
          ((y.1, y.2, ExtSimplex.vertex 0) : Total r d 0)) (by fun_prop) hx
        fun y hy => (hmem y).1 hy) ((hbox _).1 hx'))
    · have hc := σ.proper ((fun t => (t, ExtSimplex.vertex 0)) '' K)
        (by rintro _ ⟨t, ht, rfl⟩; exact (hbox t).1 (hK t ht)) (hKc.image (by fun_prop))
      convert hc.image (f := fun x : Total r d 0 => (x.1, x.2.1)) (by fun_prop) using 1
      ext y
      constructor
      · rintro ⟨hy, hyK⟩
        exact ⟨(y.1, y.2, ExtSimplex.vertex 0), ⟨(hmem y).1 hy, ⟨y.2, hyK, rfl⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hx, t, ht, hxt⟩, rfl⟩
        have h1 : x.2.1 = t := (congrArg Prod.fst hxt).symm
        rw [hσ] at hx
        exact ⟨hx, show x.2.1 ∈ K from h1 ▸ ht⟩
  · rintro ⟨hI, hbox, hbd, hcl, hprop, hcut⟩
    have hloc : ∀ x : Total r d 0, (x.1, x.2.1) ∈ M → ∃ (c : ℕ)
        (F : (Fin r → ℝ) × (Fin d → ℝ) → Fin c → ℝ), c + 1 + (n + 0) = r + d + (0 + 1) ∧
          IsLocalEquation M (x.1, x.2.1) F := fun x hx => by
      obtain ⟨c, F, hc, hF⟩ := hM _ hx
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hc
      exact ⟨c, F, by omega, hF⟩
    refine ⟨⟨fun i => ⟨fun j _ => (I i).1 j, fun j _ => (I i).2 j,
        fun _ => ExtSimplex.isSmooth_const _, fun _ => ExtSimplex.isSmooth_const _,
        fun j _ => (hI i).1 j, fun _ _ hab _ => (hI i).2.1 hab, fun _ _ hab _ => (hI i).2.2 hab⟩,
      {x | (x.1, x.2.1) ∈ M}, fun x hx => hbox _ hx, ?_, fun x hx hx' => ?_, fun K hK hKc => ?_,
      fun x hx => ?_, fun i j x hx h1 h2 => ?_⟩, fun _ _ => rfl, rfl⟩
    · refine hbd.subset ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x.1, x.2.1), hx, rfl⟩
    · exact hcl (x.1, x.2.1) (map_mem_closure (f := fun y : Total r d 0 => (y.1, y.2.1))
        (by fun_prop) hx fun y hy => hy) hx'
    · convert (hprop (Prod.fst '' K) (by rintro _ ⟨q, hq, rfl⟩; exact hK hq)
        (hKc.image continuous_fst)).image
        (f := fun y => ((y.1, y.2, ExtSimplex.vertex 0) : Total r d 0)) (by fun_prop) using 1
      ext x
      constructor
      · rintro ⟨hx, hxK⟩
        exact ⟨(x.1, x.2.1), ⟨hx, ⟨x.2, hxK, rfl⟩⟩,
          Prod.ext rfl (Prod.ext rfl (ExtSimplex.eq_vertex_zero _).symm)⟩
      · rintro ⟨y, ⟨hy, q, hq, hqy⟩, rfl⟩
        refine ⟨hy, ?_⟩
        have h1 : (y.2, ExtSimplex.vertex 0) = q :=
          Prod.ext hqy.symm (ExtSimplex.eq_vertex_zero _).symm
        change (y.2, ExtSimplex.vertex 0) ∈ K
        rw [h1]
        exact hq
    · obtain ⟨c, F, hc, hF⟩ := hloc x hx
      have h := isLocalEquation_equation hF
      refine ⟨⟨x, hx, rfl⟩, c + 1, HigherFusion.LevelBordism.equation F,
        by rw [finrank_ambient]; exact hc, h, fun e he => h.simplexProj_mem hx he,
        fun w hw => ⟨0, by simp, ?_⟩⟩
      rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
    · obtain ⟨c, F, hc, hF⟩ := hloc x hx
      have h := isLocalEquation_equation hF
      refine ⟨⟨x, hx, rfl⟩, c + 1, HigherFusion.LevelBordism.equation F,
        by rw [finrank_ambient]; exact hc, h, fun e he => h.cutProj_mem hx i he, fun w hw => ?_⟩
      obtain ⟨-, hcut'⟩ := hcut i j ⟨_, hx⟩ h1 h2
      obtain ⟨v, hv, hvw⟩ := hcut' fun m => w.1 ⟨m.1, m.2⟩
      rw [tangentSpace_eq_ker hF hx, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
      rw [fderiv_coordinates] at hvw
      refine ⟨(v.1, v.2, 0), ?_, Prod.ext (funext fun m => congrFun hvw ⟨m.1, m.2⟩)
        (eq_zero_of_mem_simplexDirection_zero hw.2).symm⟩
      rw [HigherFusion.LevelBordism.fderiv_equation hF.1]
      refine (congrArg₂ Fin.snoc hv rfl).trans (funext fun a => ?_)
      cases a using Fin.lastCases with
      | last => simp
      | cast a => simp

end Published3.Submanifold
