import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.CircleCurves
import Canon.Lemmas.Links3.Proofs.Surface.MaximalCutSystem
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Published3.Trisection.Bracket
import Canon.Trisection.Proofs.Loose.Code
import Canon.Trisection.Proofs.Loose.RegularInput
import Canon.Trisection.Proofs.Move.Input

/-!
# The trisection bracket is the value of a loose system

The proofs on trisections give a number to a loose system of coloured curves on an oriented surface,
by way of a marking of its crossings.  For an involutory Hopf triplet with its cotraces this is the
official trisection bracket of the three systems of curves of one colour, read as maps of the
circle.  Every three systems of smoothly embedded circles are of this form, and they have a bracket
exactly when they are loose.

## Main results

* `Published3.Links.TrisectionBracket.isCrossing_iff`: signs of crossings.
* `Published3.Links.TrisectionBracket.isLooseSystem_of_isCodeOf`,
  `Published3.Links.TrisectionBracket.exists_isCodeOf_of_marking`: codes and markings.
* `Published3.Links.TrisectionBracket.isBracketInput_iff`: involutory triplets with cotraces.
* `Published3.Links.TrisectionBracket.isTrisectionBracket_iff`: the bracket.
-/

open Set Function Module Canon HandleCalculus
open scoped Manifold ContDiff Real

noncomputable section

namespace Published3.Links.TrisectionBracket

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S}

/-- **Signs of crossings**: two curves cross with a sign, as maps of the circle, when they are
transverse there and the sign is that of the frame of their velocities. -/
theorem isCrossing_iff {γ δ : SimpleClosedCurve (𝓡 2) S} {s t : ℝ} {ε : ℤˣ} :
    Trisection.IsCrossing o (circleOfCurve γ) (circleOfCurve δ) (2 * π * s) (2 * π * t) ε ↔
      γ s = δ t ∧ Submodule.span ℝ {γ.velocity s, δ.velocity t} = ⊤ ∧
        (ε = 1 ↔ IsPositivePair o.toOther (γ s) (γ.velocity s) (δ.velocity t)) := by
  have hπ : 2 * π ≠ 0 := by positivity
  have c : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [Trisection.IsCrossing, circleOfCurve_exp, circleOfCurve_exp]
  refine and_congr_right fun _ => ?_
  set v := ![γ.velocity s, δ.velocity t] ∘ Fin.cast c with hv
  have hrange : range v = {γ.velocity s, δ.velocity t} := by
    rw [← Matrix.range_cons_cons_empty, hv]
    exact (finCongr c).surjective.range_comp _
  have hvel : (fun i => ![Trisection.velocity (circleOfCurve γ) (2 * π * s),
      Trisection.velocity (circleOfCurve δ) (2 * π * t)] (finCongr c i)) =
        fun i => (2 * π)⁻¹ • v i := by
    funext i
    obtain ⟨j, rfl⟩ := (finCongr c).symm.surjective i
    rw [velocity_eq_smul (circleOfCurve_exp γ), velocity_eq_smul (circleOfCurve_exp δ),
      mul_div_cancel_left₀ _ hπ, mul_div_cancel_left₀ _ hπ]
    fin_cases j <;> simp [hv]
  have key : ∀ e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      e.orientation = o.toFun (γ s) →
      ((0 < ((ε : ℤ) : ℝ) * e.det fun i =>
          ![Trisection.velocity (circleOfCurve γ) (2 * π * s),
            Trisection.velocity (circleOfCurve δ) (2 * π * t)] (finCongr c i)) ↔
        Submodule.span ℝ {γ.velocity s, δ.velocity t} = ⊤ ∧
          (ε = 1 ↔ IsPositivePair o.toOther (γ s) (γ.velocity s) (δ.velocity t))) := by
    intro e he
    have hspan : Submodule.span ℝ {γ.velocity s, δ.velocity t} = ⊤ ↔ e.det v ≠ 0 := by
      rw [← isUnit_iff_ne_zero, ← e.is_basis_iff_det, ← hrange]
      exact ⟨fun h => ⟨linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp), h⟩,
        And.right⟩
    have hpos : IsPositivePair o.toOther (γ s) (γ.velocity s) (δ.velocity t) ↔ 0 < e.det v := by
      rw [← Canon.Basis.isPositiveFrame_orientation, he]
      rfl
    rw [hspan, hpos, hvel, AlternatingMap.map_smul_univ, smul_eq_mul, mul_left_comm,
      mul_pos_iff_of_pos_left (Finset.prod_pos fun _ _ => by positivity)]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using fun h : 0 < e.det v => h.ne'
    · simpa [lt_iff_le_and_ne (b := (0 : ℝ))] using and_comm
  constructor
  · intro h
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨Fin.cast c.symm 0⟩
    have he := Basis.orientation_adjustToOrientation (finBasis ℝ (EuclideanSpace ℝ (Fin 2)))
      (o.toFun (γ s))
    exact (key _ he).1 (h _ he)
  · exact fun h e he => (key e he).2 h

variable {I : Type*} {col : I → Fin 3} {γ : I → SimpleClosedCurve (𝓡 2) S} {g : Fin 3 → ℕ}
  (e : ∀ c, Fin (g c) ≃ {i // col i = c})

/-- The crossings that miss the colour `m` are those of the curves of the two other colours. -/
theorem isSystemPairCode_of_marking {X : Type} {M : Marking col X} {pt : X → S}
    (hM : IsMarkingOf o.toOther γ M pt) (hl : IsLooseSystem col γ)
    (hwin : ∀ x i, M.On x i → M.pos x i ∈ Ico (0 : ℝ) (0 + 1)) {m a b : Fin 3} (ha : a = m + 1)
    (hb : b = m + 2) {n : ℕ} {A B : Type*} (f : Fin n ≃ {x // M.miss x = m})
    {La : Fin (g a) → List A} {Lb : Fin (g b) → List B} {ιa : Fin n → A} {ιb : Fin n → B}
    {pa : A → ℝ} {pb : B → ℝ} (hpa : ∀ x, pa (ιa x) = 2 * π * M.time (f x) a)
    (hpb : ∀ x, pb (ιb x) = 2 * π * M.time (f x) b)
    (hLa : ∀ i x, ιa x ∈ La i ↔ M.On (f x) (e a i))
    (hLb : ∀ i x, ιb x ∈ Lb i ↔ M.On (f x) (e b i)) :
    TripleCode.IsSystemPairCode o (fun i => circleOfCurve (γ (e a i)))
      (fun i => circleOfCurve (γ (e b i))) La Lb ιa ιb pa pb fun x => M.sign (f x) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hpos : ∀ {c} (i : Fin (g c)) x, M.time x c = M.pos x (e c i) := fun i x => by
    rw [Marking.pos, (e _ i).2]
  have hcur : ∀ {c} (i : Fin (g c)) {x}, M.On x (e c i) → M.curve x c = e c i := fun i x hx => by
    conv_rhs => rw [← hx.2, (e _ i).2]
  have hab : a ≠ b := by
    rw [ha, hb]
    exact (add_one_ne m).2.2
  refine fun i j => ⟨fun _ _ x hi hj => ?_, fun _ _ s hs t ht hst => ?_⟩
  · rw [hLa] at hi
    rw [hLb] at hj
    have hi' := hM.apply_pos _ _ hi
    have hj' := hM.apply_pos _ _ hj
    have hsg := hM.sign_iff (f x).1
    rw [(f x).2, ← ha, ← hb, hcur i hi, hcur j hj, hpos i, hpos j, ← hi'] at hsg
    rw [hpa, hpb, hpos i, hpos j]
    exact isCrossing_iff.2 ⟨hi'.trans hj'.symm,
      hl.transverse _ _ (by rwa [(e a i).2, (e b j).2]) _ _ (hi'.trans hj'.symm), hsg⟩
  · have key : ∀ {c} (k : Fin (g c)), ∀ u ∈ Ico (0 : ℝ) (2 * π), ∀ x, M.On x (e c k) →
        circleOfCurve (γ (e c k)) (Circle.exp u) = pt x → 2 * π * M.time x c = u := by
      intro c k u hu x hx hxu
      rw [← mul_div_cancel₀ u h2.ne', circleOfCurve_exp] at hxu
      obtain ⟨z, hz⟩ := (γ (e c k)).injective_mod _ _ ((hM.apply_pos x _ hx).trans hxu.symm)
      have hw := hwin x _ hx
      have hd : u / (2 * π) ∈ Ico (0 : ℝ) 1 :=
        ⟨div_nonneg hu.1 h2.le, (div_lt_one h2).2 hu.2⟩
      obtain rfl : z = 0 := by
        have h₁ : (-1 : ℝ) < z := by linarith [hd.1, hw.2]
        have h₂ : (z : ℝ) < 1 := by linarith [hd.2, hw.1]
        have : (-1 : ℤ) < z := by exact_mod_cast h₁
        have : z < 1 := by exact_mod_cast h₂
        omega
      rw [Int.cast_zero, add_zero] at hz
      rw [hpos k, ← hz, mul_div_cancel₀ _ h2.ne']
    have hmi : circleOfCurve (γ (e a i)) (Circle.exp s) ∈ (γ (e a i)).range := by
      rw [← range_circleOfCurve]
      exact mem_range_self _
    have hmj : circleOfCurve (γ (e a i)) (Circle.exp s) ∈ (γ (e b j)).range := by
      rw [← range_circleOfCurve]
      exact ⟨_, hst.symm⟩
    obtain ⟨x, hx⟩ := hM.exists_crossing _ _ _ (by rwa [(e a i).2, (e b j).2]) hmi hmj
    have hxi := hM.on_of_mem x _ (hx.symm ▸ hmi)
    have hxj := hM.on_of_mem x _ (hx.symm ▸ hmj)
    have hm : M.miss x = m := by
      have h₁ := hxi.1
      have h₂ := hxj.1
      rw [(e a i).2, ha] at h₁
      rw [(e b j).2, hb] at h₂
      exact (by decide : ∀ μ m : Fin 3, m + 1 ≠ μ → m + 2 ≠ μ → μ = m) _ _ h₁ h₂
    refine ⟨f.symm ⟨x, hm⟩, ?_, ?_, ?_, ?_⟩
    · rw [hLa, Equiv.apply_symm_apply]; exact hxi
    · rw [hLb, Equiv.apply_symm_apply]; exact hxj
    · rw [hpa, Equiv.apply_symm_apply]; exact key i s hs x hxi hx.symm
    · rw [hpb, Equiv.apply_symm_apply]; exact key j t ht x hxj (hst.symm.trans hx.symm)

/-- **Codes and markings**: a marking with positions in the unit interval gives a code of the
curves with the same value. -/
theorem exists_isCodeOf_of_marking [Finite I] {X : Type} [Finite X] {M : Marking col X} {pt : X → S}
    (hM : IsMarkingOf o.toOther γ M pt) (hl : IsLooseSystem col γ)
    (hwin : ∀ x i, M.On x i → M.pos x i ∈ Ico (0 : ℝ) (0 + 1))
    {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
    [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C] [HopfAlgebra k C]
    [FiniteDimensional k C] (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) :
    ∃ (nAB nBC nCA : ℕ) (L : TripleCode (g 0) (g 1) (g 2) (Fin nAB) (Fin nBC) (Fin nCA)),
      L.IsCodeOf o (fun i => circleOfCurve (γ (e 0 i))) (fun i => circleOfCurve (γ (e 1 i)))
          (fun i => circleOfCurve (γ (e 2 i))) ∧
        L.value P Q R ΛA ΛB ΛC = M.value P Q R ΛA ΛB ΛC := by
  classical
  have := Fintype.ofFinite X
  let f : ∀ m, Fin (Nat.card {x // M.miss x = m}) ≃ {x // M.miss x = m} := fun m =>
    (Finite.equivFin _).symm
  have h2 : (0 : ℝ) < 2 * π := by positivity
  let fst {a b : Fin 3} (s : Fin (Nat.card {x // M.miss x = a}) ⊕
    Fin (Nat.card {x // M.miss x = b})) : X := Sum.elim (fun x => (f a x).1) (fun x => (f b x).1) s
  have hmem : ∀ {a b c : Fin 3}, a ≠ b → c ≠ a → c ≠ b → ∀ (i : Fin (g c)) s,
      s ∈ (M.curveWord a b (e c i)).map ((f a).symm.sumCongr (f b).symm) ↔
        M.On (fst s) (e c i) := by
    intro a b c hab hca hcb i s
    have hc : col (e c i) = c := (e c i).2
    rw [List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [Marking.mem_curveWord hab (hc.symm ▸ hca) (hc.symm ▸ hcb)] at hs
      cases s <;> simpa [Marking.forget, fst] using hs
    · intro hs
      refine ⟨Sum.map (f a) (f b) s, ?_, by cases s <;> simp⟩
      rw [Marking.mem_curveWord hab (hc.symm ▸ hca) (hc.symm ▸ hcb)]
      cases s <;> exact hs
  have hang : ∀ {a b c : Fin 3}, a ≠ b → c ≠ a → c ≠ b → TripleCode.IsAngles
      (fun i => (M.curveWord a b (e c i)).map ((f a).symm.sumCongr (f b).symm))
      fun s => 2 * π * M.time (fst s) c := by
    intro a b c hab hca hcb
    refine ⟨fun s => ?_, fun i => ?_⟩
    · have hc : c ≠ M.miss (fst s) := by
        rcases s with s | s
        · exact fun h => hca (h.trans (f a s).2)
        · exact fun h => hcb (h.trans (f b s).2)
      have hw := hwin _ _ (Marking.on_curve hc)
      rw [Marking.pos_curve hc] at hw
      exact ⟨mul_nonneg h2.le hw.1, by nlinarith [hw.2]⟩
    · have hc : col (e c i) = c := (e c i).2
      have hp := Marking.pairwise_curveList (M := M) (i := (e c i).1)
      rw [← Marking.map_forget_curveWord hab (hc.symm ▸ hca) (hc.symm ▸ hcb),
        List.pairwise_map] at hp
      refine List.pairwise_map.2 (hp.imp fun {x y} h => mul_lt_mul_of_pos_left ?_ h2)
      rw [Marking.pos, Marking.pos, hc] at h
      cases x <;> cases y <;> simpa [Marking.forget, fst] using h
  let L : TripleCode (g 0) (g 1) (g 2) (Fin (Nat.card {x // M.miss x = 2}))
      (Fin (Nat.card {x // M.miss x = 0})) (Fin (Nat.card {x // M.miss x = 1})) :=
    { curveA := fun i => (M.curveWord 2 1 (e 0 i)).map ((f 2).symm.sumCongr (f 1).symm)
      curveB := fun i => (M.curveWord 2 0 (e 1 i)).map ((f 2).symm.sumCongr (f 0).symm)
      curveC := fun i => (M.curveWord 0 1 (e 2 i)).map ((f 0).symm.sumCongr (f 1).symm)
      signAB := fun x => M.sign (f 2 x)
      signBC := fun x => M.sign (f 0 x)
      signCA := fun x => M.sign (f 1 x) }
  refine ⟨_, _, _, L, ⟨⟨once_map _ (M.isSimple_toCode e).curveA_once,
    once_map _ (M.isSimple_toCode e).curveB_once, once_map _ (M.isSimple_toCode e).curveC_once⟩,
    _, _, _, hang (by decide) (by decide) (by decide), hang (by decide) (by decide) (by decide),
    hang (by decide) (by decide) (by decide), ?_, ?_, ?_⟩, ?_⟩
  · exact isSystemPairCode_of_marking e hM hl hwin (m := 2) rfl rfl (f 2) (fun _ => rfl)
      (fun _ => rfl) (fun i x => hmem (by decide) (by decide) (by decide) i _)
      fun i x => hmem (by decide) (by decide) (by decide) i _
  · exact isSystemPairCode_of_marking e hM hl hwin (m := 0) rfl rfl (f 0) (fun _ => rfl)
      (fun _ => rfl) (fun i x => hmem (by decide) (by decide) (by decide) i _)
      fun i x => hmem (by decide) (by decide) (by decide) i _
  · exact isSystemPairCode_of_marking e hM hl hwin (m := 1) rfl rfl (f 1) (fun _ => rfl)
      (fun _ => rfl) (fun i x => hmem (by decide) (by decide) (by decide) i _)
      fun i x => hmem (by decide) (by decide) (by decide) i _
  · rw [Marking.value_eq_toCode P Q R ΛA ΛB ΛC M e]
    exact TripleCode.value_equiv P Q R ΛA ΛB ΛC (M.toCode e) L (Equiv.refl _) (Equiv.refl _)
      (Equiv.refl _) (f 2).symm (f 0).symm (f 1).symm (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun x => by simp [L, Marking.toCode]) (fun x => by simp [L, Marking.toCode])
      fun x => by simp [L, Marking.toCode]

omit [IsManifold (𝓡 2) ∞ S] in
/-- Every point of a curve has an angle in one turn. -/
theorem exists_angle {γ : SimpleClosedCurve (𝓡 2) S} {z : S} (h : z ∈ γ.range) :
    ∃ s ∈ Ico 0 (2 * π), circleOfCurve γ (Circle.exp s) = z := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, ht, hs⟩ := γ.periodic.exists_mem_Ico₀ one_pos s
  have h2 : (0 : ℝ) < 2 * π := by positivity
  exact ⟨2 * π * t, ⟨mul_nonneg h2.le ht.1, by nlinarith [ht.2]⟩,
    (circleOfCurve_exp γ t).trans hs.symm⟩

/-- The curves of two systems with a record of their crossings are transverse. -/
theorem isTransverse_of_isSystemPairCode {m n d : ℕ} {A B : Type*}
    {a : Fin m → SimpleClosedCurve (𝓡 2) S} {b : Fin n → SimpleClosedCurve (𝓡 2) S}
    {La : Fin m → List A} {Lb : Fin n → List B} {ιa : Fin d → A} {ιb : Fin d → B}
    {pa : A → ℝ} {pb : B → ℝ} {ε : Fin d → ℤˣ}
    (h : TripleCode.IsSystemPairCode o (fun i => circleOfCurve (a i)) (fun i => circleOfCurve (b i))
      La Lb ιa ιb pa pb ε) (i : Fin m) (j : Fin n) : (a i).IsTransverse (b j) := by
  intro s t hst
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hI : ∀ s : ℝ, 2 * π * Int.fract s ∈ Ico 0 (2 * π) := fun s =>
    ⟨mul_nonneg h2.le (Int.fract_nonneg s), by nlinarith [Int.fract_lt_one s]⟩
  have hf : ∀ (γ : SimpleClosedCurve (𝓡 2) S) s, γ (Int.fract s) = γ s := fun γ s => by
    have := γ.periodic.int_mul ⌊s⌋ (Int.fract s)
    rw [mul_one, Int.fract_add_floor] at this
    exact this.symm
  have he : circleOfCurve (a i) (Circle.exp (2 * π * Int.fract s)) =
      circleOfCurve (b j) (Circle.exp (2 * π * Int.fract t)) := by
    rw [circleOfCurve_exp, circleOfCurve_exp, hf, hf, hst]
  obtain ⟨x, hxi, hxj, hxs, hxt⟩ := (h i j).2 0 0 _ (hI s) _ (hI t) he
  have hc := (h i j).1 0 0 x hxi hxj
  rw [hxs, hxt] at hc
  have := (isCrossing_iff.1 hc).2.1
  rwa [← (a i).velocity_add_int _ ⌊s⌋, ← (b j).velocity_add_int _ ⌊t⌋, Int.fract_add_floor,
    Int.fract_add_floor] at this

/-- **Curves with a code are loose**: they are transverse and no three of them meet in a point. -/
theorem isLooseSystem_of_isCodeOf {nAB nBC nCA : ℕ}
    {L : TripleCode (g 0) (g 1) (g 2) (Fin nAB) (Fin nBC) (Fin nCA)}
    (h : L.IsCodeOf o (fun i => circleOfCurve (γ (e 0 i))) (fun i => circleOfCurve (γ (e 1 i)))
      (fun i => circleOfCurve (γ (e 2 i))))
    (hd : ∀ i j, col i = col j → i ≠ j → Disjoint (γ i).range (γ j).range) :
    IsLooseSystem col γ := by
  obtain ⟨-, pA, pB, pC, hA, -, -, hAB, hBC, hCA⟩ := h
  have hsurj : ∀ {i c}, col i = c → ∃ j, (e c j).1 = i := fun {i c} hc =>
    ⟨(e c).symm ⟨i, hc⟩, by rw [Equiv.apply_symm_apply]⟩
  have htr : ∀ i j, col j = col i + 1 → (γ i).IsTransverse (γ j) := fun i j hij => by
    obtain h | h | h := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) (col i) <;>
      obtain ⟨i, rfl⟩ := hsurj h <;> rw [h] at hij <;> obtain ⟨j, rfl⟩ := hsurj hij
    · exact isTransverse_of_isSystemPairCode hAB i j
    · exact isTransverse_of_isSystemPairCode hBC i j
    · exact isTransverse_of_isSystemPairCode hCA i j
  refine ⟨hd, fun i j hij => ?_, fun i j l h₁ h₂ h₃ z hi hj hl => ?_⟩
  · rcases (by decide : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1) _ _ hij with h | h
    · exact htr i j h
    · exact (htr j i h).symm
  · have h3 : ∀ c, ∃ m : Fin (g c), z ∈ (γ (e c m)).range := fun c => by
      have hc : c = col i ∨ c = col j ∨ c = col l := by
        generalize col i = a, col j = b, col l = d at h₁ h₂ h₃
        revert a b d c
        decide
      rcases hc with h | h | h <;> obtain ⟨m, hm⟩ := hsurj h.symm <;> exact ⟨m, by rwa [hm]⟩
    obtain ⟨i, hi⟩ := h3 0
    obtain ⟨j, hj⟩ := h3 1
    obtain ⟨l, hl⟩ := h3 2
    obtain ⟨s, hs, hsz⟩ := exists_angle hi
    obtain ⟨t, ht, htz⟩ := exists_angle hj
    obtain ⟨u, hu, huz⟩ := exists_angle hl
    obtain ⟨x, hx, -, hxs, -⟩ := (hAB i j).2 0 0 s hs t ht (hsz.trans htz.symm)
    obtain ⟨y, -, hy, -, hys⟩ := (hCA l i).2 0 0 u hu s hs (huz.trans hsz.symm)
    exact Sum.inl_ne_inr (eq_of_mem_of_angle_eq (hA.2 i) hx hy (hxs.trans hys.symm))

section Bracket

universe u

variable {k A B C : Type u} [Field k] [CharZero k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
  [HopfAlgebra k C] [FiniteDimensional k C] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
  {R : C →ₗ[k] A →ₗ[k] k} {ΛA : A} {ΛB : B} {ΛC : C}

/-- **Cotraces** of an involutory Hopf algebra are the multiples of the official one. -/
theorem isCotrace_iff (hS : Hopf.IsInvolutory k A) :
    IsCotrace k ΛA ↔ ∃ c : k, c • cotrace k A = ΛA := by
  have hc := isCotrace_regularElement hS
  refine ⟨fun h => ?_, fun ⟨c, hc'⟩ => hc' ▸ hc.smul c⟩
  have h0 := counit_regularElement_ne_zero hS
  have e := (h.right (Hopf.regularElement k A)).symm.trans (hc.left ΛA)
  exact ⟨(Coalgebra.counit (R := k) (Hopf.regularElement k A))⁻¹ * Coalgebra.counit (R := k) ΛA, by
    rw [mul_smul, cotrace, ← e, inv_smul_smul₀ h0]⟩

/-- **Involutory triplets**: the input of the value of loose systems is an involutory triplet with
multiples of the official cotraces. -/
theorem isBracketInput_iff : IsBracketInput P Q R ΛA ΛB ΛC ↔ IsInvolutoryTriplet P Q R ∧
    (∃ a : k, a • cotrace k A = ΛA) ∧ (∃ b : k, b • cotrace k B = ΛB) ∧
      ∃ c : k, c • cotrace k C = ΛC := by
  constructor
  · rintro ⟨h, hA, hB, hC, a, b, c⟩
    exact ⟨⟨h, hA, hB, hC⟩, (isCotrace_iff hA).1 a, (isCotrace_iff hB).1 b, (isCotrace_iff hC).1 c⟩
  · rintro ⟨⟨h, hA, hB, hC⟩, a, b, c⟩
    exact ⟨h, hA, hB, hC, (isCotrace_iff hA).2 a, (isCotrace_iff hB).2 b, (isCotrace_iff hC).2 c⟩

variable [T2Space S] [Finite I] {z : k}

/-- **The trisection bracket** of an involutory triplet is the value of the loose system that the
curves form. -/
theorem isTrisectionBracket_iff (h : IsInvolutoryTriplet P Q R) :
    IsTrisectionBracket P Q R o (fun i => circleOfCurve (γ (e 0 i)))
        (fun i => circleOfCurve (γ (e 1 i))) (fun i => circleOfCurve (γ (e 2 i))) z ↔
      IsLooseSystem col γ ∧ HasLooseValue P Q R (cotrace k A) (cotrace k B) (cotrace k C)
        o.toOther col γ z := by
  have hd : ∀ c, IsMulticurve ∞ (𝓡 2) (fun i => circleOfCurve (γ (e c i))) ↔
      ∀ i j, col i = c → col j = c → i ≠ j → Disjoint (γ i).range (γ j).range := fun c => by
    simp only [IsMulticurve, range_circleOfCurve, isSmoothEmbedding_circleOfCurve, implies_true,
      true_and]
    refine ⟨fun h i j hi hj hij => ?_, fun h i j hij =>
      h _ _ (e c i).2 (e c j).2 fun hij' => hij ((e c).injective (Subtype.ext hij'))⟩
    have hne : (⟨i, hi⟩ : {i // col i = c}) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
    simpa using h ((e c).symm.injective.ne hne)
  constructor
  · rintro ⟨hA, hB, hC, nAB, nBC, nCA, L, hL, rfl⟩
    have hl := isLooseSystem_of_isCodeOf e hL fun i j hij => by
      rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) (col j) with h | h | h
      exacts [(hd 0).1 hA i j (hij.trans h) h, (hd 1).1 hB i j (hij.trans h) h,
        (hd 2).1 hC i j (hij.trans h) h]
    obtain ⟨X, _, M, pt, hM, hwin⟩ := hl.exists_isMarkingOf o.toOther fun _ => 0
    obtain ⟨_, _, _, L', hL', hv⟩ := exists_isCodeOf_of_marking e hM hl hwin P Q R (cotrace k A)
      (cotrace k B) (cotrace k C)
    exact ⟨hl, X, inferInstance, M, pt, hM, hv.symm.trans (TripleCode.value_eq_of_isCodeOf hL hL'
      P Q R _ _ _)⟩
  · rintro ⟨hl, hz⟩
    obtain ⟨X, _, M, pt, hM, hwin⟩ := hl.exists_isMarkingOf o.toOther fun _ => 0
    obtain ⟨_, _, _, L, hL, hv⟩ := exists_isCodeOf_of_marking e hM hl hwin P Q R (cotrace k A)
      (cotrace k B) (cotrace k C)
    have hb : IsBracketInput P Q R (cotrace k A) (cotrace k B) (cotrace k C) :=
      isBracketInput_iff.2 ⟨h, ⟨1, one_smul _ _⟩, ⟨1, one_smul _ _⟩, 1, one_smul _ _⟩
    have hdis : ∀ c i j, col i = c → col j = c → i ≠ j → Disjoint (γ i).range (γ j).range :=
      fun c i j hi hj => hl.disjoint i j (hi.trans hj.symm)
    exact ⟨(hd 0).2 (hdis 0), (hd 1).2 (hdis 1), (hd 2).2 (hdis 2), _, _, _, L, hL,
      (hz.unique hb hl ⟨X, inferInstance, M, pt, hM, rfl⟩).trans hv.symm⟩

end Bracket

end Published3.Links.TrisectionBracket
