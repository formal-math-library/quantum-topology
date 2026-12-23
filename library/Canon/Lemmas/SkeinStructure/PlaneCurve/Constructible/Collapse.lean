/-
Euler characteristics of quotients that collapse closed subsets.
-/
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SkeinStructure.PlaneCurve.EulerUnion

/-!
# Euler characteristics of relative homeomorphisms and of collapsed quotients

A continuous map of pairs `(A, B) → (A', B')` of compact sets that is bijective off `B` exhibits
`A'` as `A` glued to `B'` along `B`. If `A` and `B` are neighbourhood retracts, the mapping
cylinder of `B → B'` on top of `A` is homotopy equivalent to `A'`, and two open sets cover it, so
`χ(A') + χ(B) = χ(A) + χ(B')` when `B'` has homology of finite type. With `B'` a point this is
the Euler characteristic of the quotient `A/B`.

## Main results

* `SkeinStructure.Constructible.eulerCharacteristic_add_of_bijOn_diff`
* `SkeinStructure.Constructible.eulerCharacteristic_collapse`
-/

open Set Topology AlgebraicTopology RealAlgebraic SkeinStructure.PlaneCurve
open scoped ContinuousMap

universe u

namespace SkeinStructure.Constructible

variable {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of the mapping cylinder of `p`, shrunk to one point of `E` at the top. -/
def cylinderPoint (p : E → E') (w : E × ℝ) : E × E' × ℝ :=
  ((1 - w.2) • w.1, p w.1, w.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The parameters of the mapping cylinder on top of a set. -/
theorem cylinder_param_cases {A B : Set E} {w : E × ℝ}
    (hw : w ∈ A ×ˢ Icc (0 : ℝ) 0 ∪ B ×ˢ Icc 0 1) (hB : B ⊆ A) :
    w.1 ∈ A ∧ w.2 ∈ Icc (0 : ℝ) 1 ∧ (w.1 ∉ B → w.2 = 0) := by
  rcases hw with ⟨h, h₂⟩ | ⟨h, h₂⟩
  · exact ⟨h, ⟨h₂.1, h₂.2.trans zero_le_one⟩, fun _ => le_antisymm h₂.2 h₂.1⟩
  · exact ⟨hB h, h₂, fun hn => absurd h hn⟩

variable [FiniteDimensional ℝ E] [TopologicalSpace E'] [T2Space E']

/-- **Relative homeomorphisms and Euler characteristics.** If a map of compact pairs is bijective
off the subsets, `χ(A') + χ(B) = χ(A) + χ(B')`. -/
theorem eulerCharacteristic_add_of_bijOn_diff {A B : Set E} {A' B' : Set E'} {p : E → E'}
    (hA : IsCompact A) (hB : IsClosed B) (hBA : B ⊆ A) (hB' : IsCompact B') (hBA' : B' ⊆ A')
    (hrA : IsNbhdRetract A) (hrB : IsNbhdRetract B) (hfB' : ∃ N, IsHomologyFinite B' N)
    (hp : ContinuousOn p A) (hpB : MapsTo p B B') (hbij : BijOn p (A \ B) (A' \ B')) :
    (∃ N, IsHomologyFinite A' N) ∧
      eulerCharacteristic A' + eulerCharacteristic B =
        eulerCharacteristic A + eulerCharacteristic B' := by
  classical
  have hBc : IsCompact B := hA.of_isClosed_subset hB hBA
  have hpA : MapsTo p A A' := fun x hx => by
    by_cases h : x ∈ B
    · exact hBA' (hpB h)
    · exact (hbij.mapsTo ⟨hx, h⟩).1
  obtain ⟨R, hR, hRm, hRid⟩ := exists_retraction_cylinder hA hB hBA hrA hrB
  set K := A ×ˢ Icc (0 : ℝ) 0 ∪ B ×ˢ Icc 0 1
  have hKc : IsCompact K := (hA.prod isCompact_Icc).union (hBc.prod isCompact_Icc)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : CompactSpace B' := isCompact_iff_compactSpace.1 hB'
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hcK : ContinuousOn (cylinderPoint p) K :=
    ((continuousOn_const.sub continuousOn_snd).smul continuousOn_fst).prodMk
      ((hp.comp continuousOn_fst fun w hw => (cylinder_param_cases hw hBA).1).prodMk
        continuousOn_snd)
  set Y : Set (E × E' × ℝ) := cylinderPoint p '' K ∪ (fun y => ((0 : E), y, (1 : ℝ))) '' B'
  -- the two parametrisations
  let f : K ⊕ B' → Y := Sum.elim (fun w => ⟨cylinderPoint p w, Or.inl ⟨w, w.2, rfl⟩⟩)
    fun y => ⟨(0, y, 1), Or.inr ⟨y, y.2, rfl⟩⟩
  have hf : Continuous f := continuous_sum_dom.2 ⟨hcK.domRestrict.subtype_mk _,
    (by fun_prop : Continuous fun y : B' => ((0 : E), (y : E'), (1 : ℝ))).subtype_mk _⟩
  have hfs : Function.Surjective f := by
    rintro ⟨_, ⟨w, hw, rfl⟩ | ⟨y, hy, rfl⟩⟩
    exacts [⟨.inl ⟨w, hw⟩, rfl⟩, ⟨.inr ⟨y, hy⟩, rfl⟩]
  let fI : C(unitInterval × (K ⊕ B'), unitInterval × Y) := ⟨_, continuous_id.prodMap hf⟩
  have hq : IsQuotientMap fI :=
    (continuous_id.prodMap hf).isClosedMap.isQuotientMap (continuous_id.prodMap hf)
      (Function.surjective_id.prodMap hfs)
  let j : A ⊕ B' → A' := Sum.elim (fun a => ⟨p a, hpA a.2⟩) fun y => ⟨y, hBA' y.2⟩
  have hj : Continuous j := continuous_sum_dom.2
    ⟨hp.domRestrict.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
  have hjs : Function.Surjective j := by
    rintro ⟨y, hy⟩
    by_cases h : y ∈ B'
    · exact ⟨.inr ⟨y, h⟩, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := hbij.surjOn ⟨hy, h⟩
      exact ⟨.inl ⟨a, ha.1⟩, rfl⟩
  let jc : C(A ⊕ B', A') := ⟨j, hj⟩
  have hjq : IsQuotientMap jc := hj.isClosedMap.isQuotientMap hj hjs
  let jI : C(unitInterval × (A ⊕ B'), unitInterval × A') := ⟨_, continuous_id.prodMap hj⟩
  have hjq' : IsQuotientMap jI :=
    (continuous_id.prodMap hj).isClosedMap.isQuotientMap (continuous_id.prodMap hj)
      (Function.surjective_id.prodMap hjs)
  -- equal points of `A ⊕ B'` are equal or lie over `B'`
  have hjeq : ∀ u v, j u = j v → u = v ∨ (j u : E') ∈ B' := by
    have hoff : ∀ a : A, (a : E) ∈ B → (p a : E') ∈ B' := fun a ha => hpB ha
    rintro (a | y) (a' | y') h
    · by_cases ha : (a : E) ∈ B
      · exact Or.inr (hoff a ha)
      by_cases ha' : (a' : E) ∈ B
      · refine Or.inr (show (p a : E') ∈ B' from ?_)
        rw [show p a = p a' from congrArg Subtype.val h]
        exact hoff a' ha'
      exact Or.inl (congrArg _ (Subtype.ext
        (hbij.injOn ⟨a.2, ha⟩ ⟨a'.2, ha'⟩ (congrArg Subtype.val h))))
    · refine Or.inr (show (p a : E') ∈ B' from ?_)
      rw [show p a = (y' : E') from congrArg Subtype.val h]
      exact y'.2
    · exact Or.inr y.2
    · exact Or.inr y.2
  have hjB : ∀ a : A, (p a : E') ∈ B' → (a : E) ∈ B := fun a h =>
    by_contra fun hn => (hbij.mapsTo ⟨a.2, hn⟩).2 h
  have hRK : ∀ a ∈ A, ∀ τ : unitInterval, R (a, τ) ∈ K := fun a ha τ => hRm ⟨ha, τ.2⟩
  have hRB : ∀ a ∈ B, ∀ τ : unitInterval, R (a, τ) = (a, (τ : ℝ)) := fun a ha τ =>
    hRid (Or.inr ⟨ha, τ.2⟩)
  -- the homotopy inverse and the homotopy downstairs
  let G₀ : C(unitInterval × (A ⊕ B'), Y) :=
    ⟨fun z => Sum.elim (fun a : A => f (.inl ⟨R (a, z.1), hRK a a.2 z.1⟩))
      (fun y => f (.inr y)) z.2, by
      exact (Homeomorph.prodSumDistrib.symm.comp_continuous_iff').1 (continuous_sum_dom.2
        ⟨hf.comp (continuous_inl.comp ((hR.comp_continuous (by fun_prop)
          fun z : unitInterval × A => ⟨z.2.2, z.1.2⟩).subtype_mk _)),
        hf.comp (continuous_inr.comp continuous_snd)⟩)⟩
  have hY₂ : ∀ z : Y, (z : E × E' × ℝ).2.1 ∈ A' := fun z => by
    obtain ⟨w | y, rfl⟩ := hfs z
    exacts [hpA (cylinder_param_cases w.2 hBA).1, hBA' y.2]
  let π : C(Y, A') := ⟨fun z => ⟨(z : E × E' × ℝ).2.1, hY₂ z⟩, by fun_prop⟩
  have hπB : ∀ τ u, (j u : E') ∈ B' → π (G₀ (τ, u)) = j u := by
    rintro τ (a | y) h
    · exact Subtype.ext (congrArg p (congrArg Prod.fst (hRB a (hjB a h) τ)))
    · rfl
  have hG1 : ∀ u v, j u = j v → G₀ (1, u) = G₀ (1, v) := by
    have key : ∀ u, (j u : E') ∈ B' → (G₀ (1, u) : E × E' × ℝ) = (0, (j u : E'), 1) := by
      rintro (a | y) h
      · show cylinderPoint p (R (a, ((1 : unitInterval) : ℝ))) = _
        rw [hRB a (hjB a h) 1]
        simp [cylinderPoint, j]
      · rfl
    intro u v h
    rcases hjeq u v h with rfl | hB''
    · rfl
    · exact Subtype.ext ((key u hB'').trans ((by rw [h] : _ = _).trans
        (key v (h ▸ hB'')).symm))
  let g : C(A', Y) := hjq.lift (G₀.comp ⟨fun u => (1, u), by fun_prop⟩) hG1
  have hg : ∀ u, g (j u) = G₀ (1, u) := fun u =>
    DFunLike.congr_fun (hjq.lift_comp (G₀.comp ⟨fun u => (1, u), by fun_prop⟩) hG1) u
  have hKf : Function.FactorsThrough (π.comp G₀) jI := fun z z' h => by
    obtain ⟨τ, u⟩ := z
    obtain ⟨τ', u'⟩ := z'
    obtain ⟨rfl, h'⟩ : τ = τ' ∧ j u = j u' := Prod.ext_iff.1 h
    rcases hjeq u u' h' with rfl | hu
    · rfl
    · exact (hπB τ u hu).trans (h'.trans (hπB τ u' (h' ▸ hu)).symm)
  let Kd : C(unitInterval × A', A') := hjq'.lift (π.comp G₀) hKf
  have hKd : ∀ τ u, Kd (τ, j u) = π (G₀ (τ, u)) := fun τ u =>
    DFunLike.congr_fun (hjq'.lift_comp (π.comp G₀) hKf) (τ, u)
  have hdown : (π.comp g).Homotopic (ContinuousMap.id A') := ⟨ContinuousMap.Homotopy.symm
    { toContinuousMap := Kd
      map_zero_left := fun y => by
        obtain ⟨a | b, rfl⟩ := hjs y
        · refine (hKd 0 _).trans (Subtype.ext ?_)
          exact congrArg p (congrArg Prod.fst
            (hRid (Or.inl ⟨a.2, left_mem_Icc.2 le_rfl⟩) : R ((a : E), 0) = ((a : E), 0)))
        · exact hKd 0 (.inr b)
      map_one_left := fun y => by
        obtain ⟨u, rfl⟩ := hjs y
        exact (hKd 1 u).trans (congrArg π (hg u).symm) }⟩
  -- the homotopy on the cylinder
  have hΩm : ∀ (τ : unitInterval) (w : K),
      (if (w : E × ℝ).1 ∈ B then ((w : E × ℝ).1, max (w : E × ℝ).2 τ)
        else R ((w : E × ℝ).1, τ)) ∈ K := by
    intro τ w
    obtain ⟨hw, hs, -⟩ := cylinder_param_cases w.2 hBA
    split_ifs with h
    · exact Or.inr ⟨h, le_max_of_le_left hs.1, max_le hs.2 τ.2.2⟩
    · exact hRK _ hw τ
  let Ω : unitInterval × K → K := fun z =>
    ⟨if (z.2 : E × ℝ).1 ∈ B then ((z.2 : E × ℝ).1, max (z.2 : E × ℝ).2 z.1)
      else R ((z.2 : E × ℝ).1, z.1), hΩm z.1 z.2⟩
  have hΩR : ∀ z : unitInterval × K, (z.2 : E × ℝ).2 = 0 →
      (Ω z : E × ℝ) = R ((z.2 : E × ℝ).1, z.1) := fun z hz => by
    show ite _ _ _ = _
    split_ifs with h
    · rw [hz, max_eq_right z.1.2.1, hRB _ h]
    · rfl
  have hΩc : Continuous Ω := by
    refine Continuous.subtype_mk ?_ _
    refine continuousOn_univ.1 ((ContinuousOn.union_of_isClosed
      (s := {z : unitInterval × K | (z.2 : E × ℝ).1 ∈ B})
      (t := {z | (z.2 : E × ℝ).2 = 0}) ?_ ?_ (hB.preimage (by fun_prop))
      (isClosed_eq (by fun_prop) continuous_const)).mono fun z _ => ?_)
    · exact (by fun_prop : ContinuousOn (fun z : unitInterval × K =>
        ((z.2 : E × ℝ).1, max (z.2 : E × ℝ).2 (z.1 : ℝ))) _).congr fun z hz => if_pos hz
    · refine ((hR.comp_continuous (by fun_prop : Continuous fun z : unitInterval × K =>
        ((z.2 : E × ℝ).1, (z.1 : ℝ))) fun z =>
          ⟨(cylinder_param_cases z.2.2 hBA).1, z.1.2⟩).continuousOn).congr fun z hz => hΩR z hz
    · by_cases h : (z.2 : E × ℝ).1 ∈ B
      exacts [Or.inl h, Or.inr ((cylinder_param_cases z.2.2 hBA).2.2 h)]
  let H₀ : C(unitInterval × (K ⊕ B'), Y) :=
    ⟨fun z => Sum.elim (fun w : K => f (.inl (Ω (z.1, w)))) (fun y => f (.inr y)) z.2, by
      exact (Homeomorph.prodSumDistrib.symm.comp_continuous_iff').1 (continuous_sum_dom.2
        ⟨hf.comp (continuous_inl.comp hΩc), hf.comp (continuous_inr.comp continuous_snd)⟩)⟩
  -- points with one image are equal or at the top
  have hfeq : ∀ u v, f u = f v → u = v ∨ ((f u : E × E' × ℝ).2.2 = 1) := by
    intro u v h
    have h' := congrArg Subtype.val h
    rcases u with w | y
    · by_cases h1 : (w : E × ℝ).2 = 1
      · exact Or.inr h1
      rcases v with w' | y'
      · obtain ⟨hx, -, hs⟩ : (1 - (w : E × ℝ).2) • (w : E × ℝ).1 =
            (1 - (w' : E × ℝ).2) • (w' : E × ℝ).1 ∧ p (w : E × ℝ).1 = p (w' : E × ℝ).1 ∧
            (w : E × ℝ).2 = (w' : E × ℝ).2 := by simpa [f, cylinderPoint] using h'
        refine Or.inl (congrArg _ (Subtype.ext (Prod.ext ?_ hs)))
        rw [← hs] at hx
        exact (smul_right_inj (sub_ne_zero.2 (Ne.symm h1))).1 hx
      · exact absurd (congrArg (fun q : E × E' × ℝ => q.2.2) h') h1
    · exact Or.inr rfl
  have hftop : ∀ τ u, (f u : E × E' × ℝ).2.2 = 1 → H₀ (τ, u) = f u := by
    rintro τ (w | y) h
    · have h1 : (w : E × ℝ).2 = 1 := h
      have hwB : (w : E × ℝ).1 ∈ B := by_contra fun hn => by
        simpa [h1] using (cylinder_param_cases w.2 hBA).2.2 hn
      refine congrArg (fun q => f (.inl q)) (Subtype.ext ?_)
      show ite _ _ _ = _
      rw [if_pos hwB, h1, max_eq_left τ.2.2]
      exact Prod.ext rfl h1.symm
    · rfl
  have hHf : Function.FactorsThrough H₀ fI := fun z z' h => by
    obtain ⟨τ, u⟩ := z
    obtain ⟨τ', u'⟩ := z'
    obtain ⟨rfl, h'⟩ : τ = τ' ∧ f u = f u' := Prod.ext_iff.1 h
    rcases hfeq u u' h' with rfl | hu
    · rfl
    · rw [hftop τ u hu, hftop τ u' (h' ▸ hu), h']
  let H : C(unitInterval × Y, Y) := hq.lift H₀ hHf
  have hH : ∀ τ u, H (τ, f u) = H₀ (τ, u) := fun τ u =>
    DFunLike.congr_fun (hq.lift_comp H₀ hHf) (τ, u)
  have hup : (g.comp π).Homotopic (ContinuousMap.id Y) := ⟨ContinuousMap.Homotopy.symm
    { toContinuousMap := H
      map_zero_left := fun z => by
        obtain ⟨w | y, rfl⟩ := hfs z
        · refine (hH 0 _).trans (congrArg (fun q => f (.inl q)) (Subtype.ext ?_))
          obtain ⟨hw, hs, h0⟩ := cylinder_param_cases w.2 hBA
          show ite _ _ _ = _
          split_ifs with h
          · simp [max_eq_left hs.1]
          · rw [show ((0 : unitInterval) : ℝ) = 0 from rfl,
              hRid (x := ((w : E × ℝ).1, (0 : ℝ))) (Or.inl ⟨hw, left_mem_Icc.2 le_rfl⟩)]
            exact Prod.ext rfl (h0 h).symm
        · exact hH 0 (.inr y)
      map_one_left := fun z => by
        obtain ⟨w | y, rfl⟩ := hfs z
        · obtain ⟨hw, hs, h0⟩ := cylinder_param_cases w.2 hBA
          refine (hH 1 _).trans (Eq.trans ?_ (hg (.inl ⟨_, hw⟩)).symm)
          refine congrArg (fun q => f (.inl q)) (Subtype.ext ?_)
          show ite _ _ _ = _
          split_ifs with h
          · show _ = R (_, _)
            rw [hRB _ h, show ((1 : unitInterval) : ℝ) = 1 from rfl, max_eq_right hs.2]
          · rfl
        · exact (hH 1 _).trans (hg (.inr y)).symm }⟩
  let e : Y ≃ₕ A' := ⟨π, g, hup, hdown⟩
  -- the two open sets of the cover
  set U : Set Y := {z | (z : E × E' × ℝ).2.2 < 2 / 3} with hU
  set V : Set Y := {z | 1 / 3 < (z : E × E' × ℝ).2.2} with hV
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hVo : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  let base : Y → E := fun z => (1 - (z : E × E' × ℝ).2.2)⁻¹ • (z : E × E' × ℝ).1
  have hlow : ∀ z : Y, (z : E × E' × ℝ).2.2 < 2 / 3 →
      base z ∈ A ∧ (z : E × E' × ℝ).2.2 ∈ Icc (0 : ℝ) 1 ∧
        (0 < (z : E × E' × ℝ).2.2 → base z ∈ B) ∧
        (z : E × E' × ℝ) = cylinderPoint p (base z, (z : E × E' × ℝ).2.2) := by
    intro z hz
    obtain ⟨w | y, rfl⟩ := hfs z
    · replace hz : (w : E × ℝ).2 < 2 / 3 := hz
      obtain ⟨hw, hs, h0⟩ := cylinder_param_cases w.2 hBA
      have hb : base (f (.inl w)) = (w : E × ℝ).1 := by
        show (1 - (w : E × ℝ).2)⁻¹ • ((1 - (w : E × ℝ).2) • (w : E × ℝ).1) = _
        rw [inv_smul_smul₀ (by linarith)]
      rw [hb]
      exact ⟨hw, hs, fun h => by_contra fun hn => h.ne' (h0 hn), rfl⟩
    · exact absurd hz (by norm_num [f])
  have hbase : ∀ S : Set Y, S ⊆ U → Continuous fun z : S => base z := fun S hS => by
    refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun z => ?_) (by fun_prop)
    have h : ((z : Y) : E × E' × ℝ).2.2 < 2 / 3 := hS z.2
    linarith
  have hpb : ∀ S : Set Y, S ⊆ U → Continuous fun z : S => p (base z) := fun S hS =>
    hp.comp_continuous (hbase S hS) fun z => (hlow z (hS z.2)).1
  -- a part below the top deforms onto a level of it
  have hdeform : ∀ (S : Set Y) (T : Set E) (c : ℝ), S ⊆ U → c ∈ Icc (0 : ℝ) 1 →
      (∀ z : S, base z ∈ T) → (∀ x ∈ T, ∃ h : cylinderPoint p (x, c) ∈ Y,
        (⟨_, h⟩ : Y) ∈ S ∧ base ⟨_, h⟩ = x ∧ x ∈ A) →
      (∀ (z : S) (τ : unitInterval), ∃ h : cylinderPoint p (base z,
        (1 - (τ : ℝ)) * ((z : Y) : E × E' × ℝ).2.2 + τ * c) ∈ Y, (⟨_, h⟩ : Y) ∈ S) →
      Nonempty (S ≃ₕ T) := by
    intro S T c hS hc hT hinv hseg
    let down : C(S, T) := ⟨fun z => ⟨base z, hT z⟩, (hbase S hS).subtype_mk _⟩
    let inv : C(T, S) := ⟨fun x => ⟨⟨_, (hinv x x.2).1⟩, (hinv x x.2).2.1⟩,
      ((((by fun_prop : Continuous fun x : T => (1 - c) • (x : E)).prodMk
        ((hp.comp_continuous continuous_subtype_val fun x => (hinv x x.2).2.2.2).prodMk
          continuous_const))).subtype_mk _).subtype_mk _⟩
    refine ⟨⟨down, inv, ⟨ContinuousMap.Homotopy.symm
      { toFun := fun w => ⟨⟨_, (hseg w.2 w.1).1⟩, (hseg w.2 w.1).2⟩
        continuous_toFun := ((Continuous.prodMk ((by fun_prop : Continuous fun w :
            unitInterval × S => 1 - ((1 - (w.1 : ℝ)) * ((w.2 : Y) : E × E' × ℝ).2.2 +
              w.1 * c)).smul ((hbase S hS).comp continuous_snd))
          (((hpb S hS).comp continuous_snd).prodMk (by fun_prop))).subtype_mk _).subtype_mk _
        map_zero_left := fun z => by
          apply Subtype.ext
          apply Subtype.ext
          simp only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
          exact (hlow z (hS z.2)).2.2.2.symm
        map_one_left := fun z => by
          apply Subtype.ext
          apply Subtype.ext
          simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
          rfl }⟩, ?_⟩⟩
    have : down.comp inv = ContinuousMap.id T :=
      ContinuousMap.ext fun x => Subtype.ext (hinv x x.2).2.2.1
    rw [this]
  have hmem : ∀ {x : E} {s : ℝ}, (x ∈ A ∧ s = 0) ∨ (x ∈ B ∧ s ∈ Icc (0 : ℝ) 1) →
      cylinderPoint p (x, s) ∈ Y := fun {x s} h =>
    Or.inl ⟨(x, s), h.imp (fun h => ⟨h.1, h.2.ge, h.2.le⟩) id, rfl⟩
  have hbase' : ∀ {x : E} {s : ℝ} (h : cylinderPoint p (x, s) ∈ Y), s ≠ 1 →
      base ⟨_, h⟩ = x := fun {x s} h hs => by
    show (1 - s)⁻¹ • ((1 - s) • x) = x
    rw [inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm hs))]
  obtain ⟨eU⟩ := hdeform U A 0 subset_rfl (left_mem_Icc.2 zero_le_one)
    (fun z => (hlow z z.2).1)
    (fun x hx => ⟨hmem (Or.inl ⟨hx, rfl⟩), by norm_num [hU, cylinderPoint],
      hbase' _ zero_ne_one, hx⟩)
    (fun z τ => by
      obtain ⟨hA', hs, hBpos, -⟩ := hlow z z.2
      refine ⟨hmem ?_, ?_⟩
      · rcases hs.1.eq_or_lt with h | h
        · exact Or.inl ⟨hA', by rw [← h]; simp⟩
        · exact Or.inr ⟨hBpos h, by nlinarith [τ.2.1, τ.2.2, hs.1],
            by nlinarith [τ.2.1, τ.2.2, hs.1, hs.2]⟩
      · have hz : ((z : Y) : E × E' × ℝ).2.2 < 2 / 3 := z.2
        show _ < (2 : ℝ) / 3
        simp only [cylinderPoint, mul_zero, add_zero]
        nlinarith [τ.2.1, τ.2.2, hs.1])
  obtain ⟨eI⟩ := hdeform (U ∩ V) B (1 / 2) inter_subset_left ⟨by norm_num, by norm_num⟩
    (fun z => (hlow z z.2.1).2.2.1 (lt_trans (by norm_num) z.2.2))
    (fun x hx => ⟨hmem (Or.inr ⟨hx, by norm_num, by norm_num⟩),
      by constructor <;> norm_num [hU, hV, cylinderPoint], hbase' _ (by norm_num), hBA hx⟩)
    (fun z τ => by
      have h₁ : ((z : Y) : E × E' × ℝ).2.2 < 2 / 3 := z.2.1
      have h₂ : (1 : ℝ) / 3 < ((z : Y) : E × E' × ℝ).2.2 := z.2.2
      obtain ⟨-, -, hBpos, -⟩ := hlow z z.2.1
      refine ⟨hmem (Or.inr ⟨hBpos (by linarith), by nlinarith [τ.2.1, τ.2.2],
        by nlinarith [τ.2.1, τ.2.2]⟩), ?_, ?_⟩
      · show _ < (2 : ℝ) / 3
        simp only [cylinderPoint]
        nlinarith [τ.2.1, τ.2.2]
      · show (1 : ℝ) / 3 < _
        simp only [cylinderPoint]
        nlinarith [τ.2.1, τ.2.2])
  obtain ⟨eV⟩ : Nonempty (V ≃ₕ B') := by
    have hhigh : ∀ z : V, ((z : Y) : E × E' × ℝ).2.1 ∈ B' ∧
        ((z : Y) : E × E' × ℝ).2.2 ≤ 1 ∧
        ∀ τ : unitInterval, ((1 - (τ : ℝ)) • ((z : Y) : E × E' × ℝ).1,
          ((z : Y) : E × E' × ℝ).2.1,
          (1 - (τ : ℝ)) * ((z : Y) : E × E' × ℝ).2.2 + τ) ∈ Y := by
      rintro ⟨z, hz⟩
      obtain ⟨w | y, rfl⟩ := hfs z
      · replace hz : (1 : ℝ) / 3 < (w : E × ℝ).2 := hz
        obtain ⟨hw, hs, h0⟩ := cylinder_param_cases w.2 hBA
        have hwB : (w : E × ℝ).1 ∈ B := by_contra fun hn => by linarith [h0 hn]
        refine ⟨hpB hwB, hs.2, fun τ => Or.inl ⟨((w : E × ℝ).1,
          (1 - (τ : ℝ)) * (w : E × ℝ).2 + τ), Or.inr ⟨hwB, ?_, ?_⟩, ?_⟩⟩
        · nlinarith [τ.2.1, τ.2.2, hs.1]
        · nlinarith [τ.2.1, τ.2.2, hs.2]
        · simp only [cylinderPoint, f, Sum.elim_inl, smul_smul]
          exact Prod.ext (by module) rfl
      · exact ⟨y.2, le_rfl, fun τ => Or.inr ⟨y, y.2, by simp [f]⟩⟩
    let down : C(V, B') := ⟨fun z => ⟨((z : Y) : E × E' × ℝ).2.1, (hhigh z).1⟩, by fun_prop⟩
    have hi : ∀ y : B', f (.inr y) ∈ V := fun y => by norm_num [hV, f]
    let inv : C(B', V) := ⟨fun y => ⟨f (.inr y), hi y⟩, (hf.comp continuous_inr).subtype_mk hi⟩
    refine ⟨⟨down, inv, ⟨ContinuousMap.Homotopy.symm
      { toFun := fun w => ⟨⟨_, (hhigh w.2).2.2 w.1⟩, by
          have h₁ : (1 : ℝ) / 3 < ((w.2 : Y) : E × E' × ℝ).2.2 := w.2.2
          show (1 : ℝ) / 3 < _
          simp only []
          nlinarith [w.1.2.1, w.1.2.2, (hhigh w.2).2.1]⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by
          apply Subtype.ext
          apply Subtype.ext
          simp
        map_one_left := fun z => by
          apply Subtype.ext
          apply Subtype.ext
          simp [down, inv, f] }⟩, ContinuousMap.Homotopic.refl _⟩⟩
  have hfin : ∀ {S : Set E}, IsCompact S → IsNbhdRetract S → ∃ N, IsHomologyFinite S N := by
    rintro S hS ⟨W, hW, hSW, r, hr, hrm, hrid⟩
    exact exists_isHomologyFinite_of_retraction hS hW hSW
      ⟨fun q => ⟨r q, hrm q.2⟩, hr.domRestrict.subtype_mk _⟩ fun q => Subtype.ext (hrid q.2)
  obtain ⟨a, ha⟩ := hfin hA hrA
  obtain ⟨b, hb⟩ := hfin hBc hrB
  obtain ⟨b', hb'⟩ := hfB'
  obtain ⟨h₁, h₂⟩ := IsHomologyFinite.of_cover U V
    (by
      rw [hUo.interior_eq, hVo.interior_eq, eq_univ_iff_forall]
      exact fun z => (lt_or_ge (z : E × E' × ℝ).2.2 (2 / 3)).imp_right fun h => by
        simp only [hV, mem_ofPred_eq]
        linarith)
    ((ha.mono (le_max_left a (max b b'))).of_homotopyEquiv eU)
    ((hb'.mono (le_max_of_le_right (le_max_right b b'))).of_homotopyEquiv eV)
    ((hb.mono (le_max_of_le_right (le_max_left b b'))).of_homotopyEquiv eI)
  refine ⟨⟨_, h₁.of_homotopyEquiv e.symm⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homotopyEquiv e, h₂,
    eulerCharacteristic_eq_of_homotopyEquiv eU, eulerCharacteristic_eq_of_homotopyEquiv eV,
    eulerCharacteristic_eq_of_homotopyEquiv eI]
  ring

/-- **The quotient that collapses a closed subset.** A surjection of a compact neighbourhood
retract `K` that is injective off `L` and sends exactly `L` to `z` has `χ(K) - χ(L) + 1` for the
Euler characteristic of its image. -/
theorem eulerCharacteristic_collapse {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Q] [T2Space Q] {K L : Set E} (hK : IsCompact K)
    (hL : IsClosed L) (hLK : L ⊆ K) (hrK : IsNbhdRetract K) (hrL : IsNbhdRetract L)
    (q : C(K, Q)) (hq : Function.Surjective q) {z : Q} (hz : ∀ x : K, q x = z ↔ (x : E) ∈ L)
    (hinj : InjOn q {x | (x : E) ∉ L}) :
    eulerCharacteristic Q + eulerCharacteristic L = eulerCharacteristic K + 1 := by
  classical
  let p : E → Q := fun x => if h : x ∈ K then q ⟨x, h⟩ else z
  have hp : ∀ x : K, p x = q x := fun x => dif_pos x.2
  have hpc : ContinuousOn p K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact q.continuous.congr fun x => (hp x).symm
  have : Unique ({z} : Set Q) := uniqueSingleton z
  have : ContractibleSpace ({z} : Set Q) :=
    (Homeomorph.homeomorphOfUnique _ Unit).contractibleSpace
  obtain ⟨-, h⟩ := eulerCharacteristic_add_of_bijOn_diff (A' := univ) (B' := {z}) (p := p) hK hL
    hLK isCompact_singleton (subset_univ _) hrK hrL ⟨1, isHomologyFinite_of_contractibleSpace⟩
    hpc (fun x hx => ((hp ⟨x, hLK hx⟩).trans ((hz _).2 hx) : p x ∈ ({z} : Set Q)))
    ⟨fun x hx => ⟨trivial, fun h => hx.2 ((hz ⟨x, hx.1⟩).1 ((hp _).symm.trans h))⟩,
      fun x hx y hy h => congrArg Subtype.val (hinj (x₁ := ⟨x, hx.1⟩) (x₂ := ⟨y, hy.1⟩) hx.2 hy.2
        ((hp ⟨x, hx.1⟩).symm.trans (h.trans (hp ⟨y, hy.1⟩)))),
      fun y hy => by
        obtain ⟨x, rfl⟩ := hq y
        exact ⟨x, ⟨x.2, fun hx => hy.2 ((hz x).2 hx)⟩, hp x⟩⟩
  have hpoint : eulerCharacteristic ({z} : Set Q) = 1 := by
    unfold eulerCharacteristic
    rw [finsum_eq_single _ 0 fun n hn => by rw [bettiNumber_of_contractibleSpace hn]; simp,
      bettiNumber_zero_of_pathConnectedSpace]
    simp
  rwa [hpoint, eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ Q)] at h

end SkeinStructure.Constructible
