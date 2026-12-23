/-
The even part of a category of symplectic type at suitable equal rank and level has trivial
Müger centre.
-/
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.Symmetric.FPdimCatInt
import Canon.Lemmas.TensorCat.SymplecticLevel.Dimension
import Canon.Lemmas.TensorCat.SymplecticLevel.SelfReverse
import Canon.Lemmas.TensorCat.WittGroup.SuperPairs

/-!
# The even part is non-degenerate

* `TensorCat.SymplecticLevel.transparent_two_boxes_or`: a non-trivial transparent simple object
  of the even part makes a diagram of two boxes transparent;
* `TensorCat.SymplecticLevel.hasTrivialMugerCenter_component_one`: for `N = 18 m + 3` with
  `36 m + 7` prime the even part has trivial Müger centre.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits KazhdanWenzl TubaWenzl

namespace TensorCat.SymplecticLevel

universe w v u

section

variable {N : ℕ} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] {X : YoungDiagram → C}

/-- A diagram in the box that is neither empty nor of odd size has at least two neighbours. -/
theorem exists_two_adjacent (hN : Odd N) {μ : YoungDiagram} (hμ : μ ∈ symplecticLabels N N)
    (heven : boxParity μ = 1) (hbot : μ ≠ ⊥) :
    ∃ ν ν', ν ≠ ν' ∧ (ν ∈ symplecticLabels N N ∧ Adjacent μ ν) ∧
      (ν' ∈ symplecticLabels N N ∧ Adjacent μ ν') := by
  classical
  have hS := isConnectedBelow_symplecticLabels N N
  have hcard : μ.card ≠ 0 := fun h => hbot (YoungDiagram.eq_bot_of_card_eq_zero h)
  obtain ⟨ν, hle, hc⟩ := exists_lower_adjacent hcard
  have hν : ν ∈ symplecticLabels N N :=
    ⟨le_trans (colLen_mono hle 0) hμ.1, le_trans (TubaWenzl.rowLen_mono hle 0) hμ.2⟩
  have hlow : Adjacent μ ν := Or.inr ⟨hle, hc⟩
  -- some exponent can be raised, as the box is not full
  obtain ⟨b, hb⟩ : ∃ b : Fin N, expo N μ b < N + b + 1 := by
    by_contra h
    push Not at h
    have hfull : ∀ b : Fin N, expo N μ b = N + b + 1 := fun b => by
      refine le_antisymm ?_ (h b)
      simp only [expo]
      have := μ.rowLen_anti 0 (b.rev : Fin N) (Nat.zero_le _)
      have := hμ.2
      omega
    have := sum_expo hμ
    simp only [hfull, add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at this
    have hodd : Odd μ.card := by
      have : μ.card = N * N := by omega
      rw [this]
      exact hN.mul hN
    have h2 : (μ.card : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 hodd
    simp only [boxParity, h2] at heven
    exact absurd heven (by decide)
  let s := Finset.univ.filter fun b : Fin N => expo N μ b < N + b + 1
  have hs : s.Nonempty := ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩
  set t := s.max' hs with ht
  have ht1 : expo N μ t < N + t + 1 := (Finset.mem_filter.1 (s.max'_mem hs)).2
  have hstrict : StrictMono (Function.update (expo N μ) t (expo N μ t + 1)) := by
    intro i j hij
    have h1 := expo_strictMono μ hij
    rcases eq_or_ne j t with rfl | hj
    · rw [Function.update_self, Function.update_of_ne hij.ne]
      omega
    · rw [Function.update_of_ne hj]
      rcases eq_or_ne i t with rfl | hi
      · rw [Function.update_self]
        have h2 : ¬ expo N μ j < N + j + 1 := fun h2 =>
          absurd (s.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)) (not_le.2 hij)
        have : (t : ℕ) < (j : ℕ) := hij
        omega
      · rwa [Function.update_of_ne hi]
  have hrange : ∀ a, 1 ≤ Function.update (expo N μ) t (expo N μ t + 1) a ∧
      Function.update (expo N μ) t (expo N μ t + 1) a ≤ 2 * N := fun a => by
    obtain ⟨h1, h2⟩ := expo_mem hμ a
    rcases eq_or_ne a t with rfl | ha
    · rw [Function.update_self]
      have := t.isLt
      omega
    · rw [Function.update_of_ne ha]
      exact ⟨h1, h2⟩
  obtain ⟨ν', hν', he⟩ := exists_expo_eq hstrict hrange
  have hup : Adjacent μ ν' := (adjacent_iff hμ hν').2 ⟨t, true, by simpa using he⟩
  refine ⟨ν, ν', fun heq => ?_, ⟨hν, hlow⟩, hν', hup⟩
  subst heq
  have h2 := sum_expo hμ
  have h3 := sum_expo hν'
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ t), Finset.sdiff_singleton_eq_erase] at h3
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at h2
  omega

omit [BraidedCategory C] in
/-- The diagrams adjacent to the one box are the three with no boxes or two. -/
theorem eq_of_adjacent_oneBox (hX : IsBoxRuleLabelling (symplecticLabels N N) X) (hN : 3 ≤ N)
    {ν : YoungDiagram} (hν : ν ∈ symplecticLabels N N) (h : Adjacent oneBox ν) :
    ν = ⊥ ∨ ν = twoRow ∨ ν = twoCol := by
  have h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet false false N N := fun μ hμ => by
    rw [labelSet_false_false]
    exact three_mem_symplecticLabels hN hN hμ
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  rw [labelSet_false_false] at h₂ h₁₁
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have hsq := IsBoxRuleLabelling.hasThreeSummandSquare ℂ hX h₂ h₁₁
  obtain ⟨hb, ⟨j⟩⟩ := hX.2.2.2.2.2 oneBox hX.2.1
  let ι := biproduct.ι (fun ν : {ν // ν ∈ symplecticLabels N N ∧ Adjacent oneBox ν} => X ν)
    (⟨ν, hν, h⟩ : {ν // ν ∈ symplecticLabels N N ∧ Adjacent oneBox ν}) ≫ j.inv
  have hne : ι ≠ 0 := fun h0 => by
    have := hX.2.2.2.1 ν hν
    refine id_nonzero (X ν) ?_
    have h1 := congrArg (fun f => f ≫ j.hom ≫ biproduct.π
      (fun ν : {ν // ν ∈ symplecticLabels N N ∧ Adjacent oneBox ν} => X ν)
      (⟨ν, hν, h⟩ : {ν // ν ∈ symplecticLabels N N ∧ Adjacent oneBox ν})) h0
    simpa [ι] using h1
  obtain ⟨sA, rA, sB, rB, s, r, -, -, -, -, -, -, -, -, -, hsum⟩ := hsq.exists_retracts ℂ
  have := hX.2.2.2.1 ν hν
  have := hsq.simple_left
  have := hsq.simple_right
  have : Simple (𝟙_ C) := simple_unit_of_isSemisimple ℂ
  have := IsLocallyFinite.hasKernels ℂ C
  have hiso : ∀ {ν'}, ν' ∈ symplecticLabels N N → Nonempty (X ν ≅ X ν') → ν = ν' :=
    fun {ν'} hν' hi => (hX.2.2.2.2.1 (X ν) inferInstance).unique ⟨hν, ⟨Iso.refl _⟩⟩ ⟨hν', hi⟩
  by_cases h1 : ι ≫ rA = 0
  · by_cases h2 : ι ≫ rB = 0
    · have h4 : ι ≫ r ≠ 0 := fun h4 => hne (by
        rw [← Category.comp_id ι, ← hsum, Preadditive.comp_add, Preadditive.comp_add,
          reassoc_of% h1, reassoc_of% h2, reassoc_of% h4]
        simp)
      have := isIso_of_hom_simple h4
      exact Or.inl (hiso hX.1 ⟨asIso (ι ≫ r) ≪≫ hX.2.2.1.some⟩)
    · have := isIso_of_hom_simple h2
      exact Or.inr (Or.inr (hiso h₁₁ ⟨asIso (ι ≫ rB)⟩))
  · have := isIso_of_hom_simple h1
    exact Or.inr (Or.inl (hiso h₂ ⟨asIso (ι ≫ rA)⟩))

open scoped Classical in
/-- A non-trivial transparent simple object of the even part makes one of the diagrams of two
boxes transparent in the even part. -/
theorem transparent_two_boxes_or (hX : IsBoxRuleLabelling (symplecticLabels N N) X) (hN : 3 ≤ N)
    (hodd : Odd N) (γ : Grading (Multiplicative (ZMod 2)) C)
    (hγ : ∀ μ ∈ symplecticLabels N N, γ.component (boxParity μ) (X μ))
    {μ : YoungDiagram} (hμ : μ ∈ symplecticLabels N N) (hμ1 : γ.component 1 (X μ))
    (htr : centralizer (γ.component 1) (X μ)) (hbot : μ ≠ ⊥) :
    centralizer (γ.component 1) (X twoRow) ∨ centralizer (γ.component 1) (X twoCol) := by
  have := hX.2.2.2.1 μ hμ
  have hparity : boxParity μ = 1 :=
    γ.eq_of_mem_of_mem (Simple.not_isZero _) (hγ μ hμ) hμ1
  obtain ⟨ν₁, ν₂, hne, h₁, h₂⟩ := exists_two_adjacent hodd hμ hparity hbot
  have : HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have : HasFiniteBiproducts C := by
    let := IsLocallyFinite.toAbelian ℂ C
    exact Abelian.hasFiniteBiproducts
  have : ∀ Y W : C, FiniteDimensional ℂ (Y ⟶ W) := IsLocallyFinite.finite_hom
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (C := C)
  obtain ⟨e, he⟩ := exists_classLabel hX
  set a := e.symm ⟨μ, hμ⟩ with ha
  set box := e.symm ⟨oneBox, hX.2.1⟩ with hbox
  obtain ⟨ia⟩ : Nonempty (a.out ≅ X μ) := by simpa [ha] using he a
  obtain ⟨ibox⟩ : Nonempty (box.out ≅ X oneBox) := by simpa [hbox] using he box
  set d := SimpleClass.dual ℂ a with hd
  have hdT : centralizer (γ.component 1) d.out := by
    obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ a
    exact fun Y hY => Centralize.of_exactPairing (X := a.out) ((htr Y hY).of_iso_left ia.symm)
  -- the multiplicity of the one box in `(d ⊗ a) ⊗ box`, computed in two ways
  obtain ⟨κ, hκ⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom ℂ (C := C) box.out
  have hmul : ∀ c : SimpleClass C, GrothendieckRing.mk c.out * GrothendieckRing.mk box.out =
      ∑ x : SimpleClass C, (if Adjacent (e c).1 (e x).1 then GrothendieckRing.mk x.out
        else (0 : GrothendieckRing C)) := by
    intro c
    obtain ⟨i⟩ := he c
    obtain ⟨_, ⟨j⟩⟩ := hX.2.2.2.2.2 (e c).1 (e c).2
    have : Finite {ν // ν ∈ symplecticLabels N N ∧ Adjacent (e c).1 ν} :=
      ((finite_labels N N).subset fun ν hν => hν.1).to_subtype
    let _ : Fintype {ν // ν ∈ symplecticLabels N N ∧ Adjacent (e c).1 ν} := Fintype.ofFinite _
    rw [GrothendieckRing.mk_eq_of_iso i, GrothendieckRing.mk_eq_of_iso ibox,
      ← GrothendieckRing.mk_tensor, GrothendieckRing.mk_eq_of_iso j,
      GrothendieckRing.mk_biproduct, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun ν _ => e.symm ⟨ν.1, ν.2.1⟩)
      (fun x hx => ⟨(e x).1, (e x).2, (Finset.mem_filter.1 hx).2⟩) (fun ν _ => ?_)
      (fun x _ => Finset.mem_univ _) (fun ν _ => ?_) (fun x _ => ?_) (fun ν _ => ?_)
    · simp [ν.2.2]
    · simp
    · simp
    · obtain ⟨i'⟩ := he (e.symm ⟨ν.1, ν.2.1⟩)
      rw [e.apply_symm_apply] at i'
      exact (GrothendieckRing.mk_eq_of_iso i').symm
  have hκout : ∀ x : SimpleClass C,
      κ (GrothendieckRing.mk x.out) = if box = x then (1 : ℤ) else 0 := fun x => by
    rw [hκ, SimpleClass.finrank_hom_out ℂ hsplit]
    split_ifs <;> simp
  have hκmul : ∀ c : SimpleClass C,
      κ (GrothendieckRing.mk c.out * GrothendieckRing.mk box.out) =
        if Adjacent (e c).1 oneBox then (1 : ℤ) else 0 := by
    intro c
    rw [hmul, map_sum, Finset.sum_eq_single box]
    · split_ifs with h1 h2 h2
      · rw [hκout, if_pos rfl]
      · exact absurd (by simpa [hbox] using h1) h2
      · exact absurd (by simpa [hbox] using h2) h1
      · rw [map_zero]
    · intro x _ hx
      split_ifs
      · rw [hκout, if_neg (Ne.symm hx)]
      · rw [map_zero]
    · simp
  set lhs := κ (GrothendieckRing.mk d.out * GrothendieckRing.mk a.out *
    GrothendieckRing.mk box.out) with hlhs
  have hA : lhs = ∑ c : SimpleClass C, (fusionCoeff ℂ d.out a.out c.out : ℤ) *
      if Adjacent (e c).1 oneBox then (1 : ℤ) else 0 := by
    rw [hlhs, GrothendieckRing.mk_out_mul_mk_out ℂ, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_mul_assoc, map_zsmul, hκmul, smul_eq_mul]
  have hB : lhs = ∑ x : SimpleClass C, if Adjacent μ (e x).1 then (1 : ℤ) else 0 := by
    rw [hlhs, mul_assoc, hmul a, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hex : (e a).1 = μ := by simp [ha]
    rw [hex]
    split_ifs with hadj
    · rw [← GrothendieckRing.mk_tensor, hκ]
      change (fusionCoeff ℂ d.out x.out box.out : ℤ) = 1
      rw [hd, SimpleClass.fusionCoeff_frobenius_of_split ℂ hsplit]
      obtain ⟨κ', hκ'⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom ℂ (C := C) x.out
      change (Module.finrank ℂ (x.out ⟶ a.out ⊗ box.out) : ℤ) = 1
      rw [← hκ', GrothendieckRing.mk_tensor, hmul a, map_sum, Finset.sum_eq_single x]
      · rw [hex, if_pos hadj, hκ', SimpleClass.finrank_hom_out ℂ hsplit]
        simp
      · intro y _ hy
        split_ifs
        · rw [hκ', SimpleClass.finrank_hom_out ℂ hsplit, if_neg (Ne.symm hy)]
          simp
        · rw [map_zero]
      · simp
    · rw [mul_zero, map_zero]
  have hB2 : (2 : ℤ) ≤ lhs := by
    rw [hB, Finset.sum_boole]
    have : ({e.symm ⟨ν₁, h₁.1⟩, e.symm ⟨ν₂, h₂.1⟩} : Finset (SimpleClass C)) ⊆
        Finset.univ.filter fun x => Adjacent μ (e x).1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [h₁.2, h₂.2]
    have hcard := Finset.card_le_card this
    rw [Finset.card_pair (fun h => hne (congrArg Subtype.val (e.symm.injective h)))] at hcard
    exact_mod_cast hcard
  by_contra hcon
  push Not at hcon
  set o := e.symm ⟨⊥, hX.1⟩ with ho
  have hone : fusionCoeff ℂ d.out a.out o.out ≤ 1 := by
    obtain ⟨io⟩ : Nonempty (o.out ≅ X ⊥) := by simpa [ho] using he o
    have hou : o = SimpleClass.unit ℂ C := SimpleClass.eq_of_nonempty_out_iso
      ⟨io ≪≫ hX.2.2.1.some.symm ≪≫ (SimpleClass.nonempty_unit_out_iso ℂ).some.symm⟩
    rw [hou, SimpleClass.fusionCoeff_unit_of_split ℂ hsplit]
    split_ifs <;> omega
  have hle : lhs ≤ 1 := by
    rw [hA, Finset.sum_eq_single o]
    · split_ifs <;> omega
    · intro c _ hc
      split_ifs with hadj
      · have hc0 : fusionCoeff ℂ d.out a.out c.out = 0 := by
          by_contra hc0
          have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hc0)
          obtain ⟨f, hf⟩ := exists_ne (0 : c.out ⟶ d.out ⊗ a.out)
          obtain ⟨r⟩ := nonempty_retract_of_hom_ne_zero ℂ f hf
          have hcT : centralizer (γ.component 1) c.out := fun Y hY =>
            (Centralize.tensor_left (hdT Y hY) ((htr Y hY).of_iso_left ia.symm)).of_retract r
          obtain ⟨ic⟩ := he c
          rcases eq_of_adjacent_oneBox hX hN (e c).2 hadj.symm with h0 | h0 | h0
          · exact hc (by rw [ho]; exact e.eq_symm_apply.2 (Subtype.ext h0))
          · exact hcon.1 fun Y hY =>
              (hcT Y hY).of_iso_left (ic ≪≫ eqToIso (congrArg X h0))
          · exact hcon.2 fun Y hY =>
              (hcT Y hY).of_iso_left (ic ≪≫ eqToIso (congrArg X h0))
        simp [hc0]
      · simp
    · simp
  omega

end

/-- **The even part is non-degenerate.** -/
theorem hasTrivialMugerCenter_component_one {A : Type w} [Ring A] {B : Set A} {m : ℕ}
    (hm : (36 * m + 7).Prime) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    {X : YoungDiagram → 𝒞.C}
    (hX : IsBoxRuleLabelling (symplecticLabels (18 * m + 3) (18 * m + 3)) X)
    (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C)
    (hγ : ∀ μ ∈ symplecticLabels (18 * m + 3) (18 * m + 3), γ.component (boxParity μ) (X μ)) :
    HasTrivialMugerCenter (γ.component 1).FullSubcategory := by
  have hF := isFusion_of_labelling 𝒞 hX
  have : ∀ Y W : 𝒞.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒞.isTensor.finite_hom
  have hN : 3 ≤ 18 * m + 3 := by omega
  have hodd : Odd (18 * m + 3) := Nat.odd_iff.2 (by omega)
  have h3 : ∀ μ : YoungDiagram, μ.card = 3 →
      μ ∈ labelSet false false (18 * m + 3) (18 * m + 3) := fun μ hμ => by
    rw [labelSet_false_false]
    exact three_mem_symplecticLabels hN hN hμ
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  rw [labelSet_false_false] at h₂ h₁₁
  have hsq := IsBoxRuleLabelling.hasThreeSummandSquare ℂ hX h₂ h₁₁
  let P := γ.component 1
  have hPf : IsFusion ℂ P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory ℂ P
  have heven : ∀ μ ∈ symplecticLabels (18 * m + 3) (18 * m + 3), μ.card % 2 = 0 →
      P (X μ) := by
    intro μ hμ hc
    have h := hγ μ hμ
    rwa [show boxParity μ = 1 by
      simp only [boxParity, (ZMod.natCast_eq_zero_iff_even).2 (Nat.even_iff.2 hc)]
      rfl] at h
  have hP2 : P (X twoRow) := heven _ h₂ (by decide)
  obtain ⟨F, _, _, _, _, hFdeg, hβ, ⟨iF⟩⟩ := exists_reversingFunctor hN 𝒞 hX γ hγ
  have hFP : ∀ Z : 𝒞.C, P Z → ∃ W, P W ∧ Nonempty (F.obj W ≅ Z) := by
    intro Z hZ
    obtain ⟨W, ⟨e⟩⟩ := (inferInstance : F.EssSurj).mem_essImage Z
    obtain ⟨n, g, V, b, hV, ⟨hb⟩, ⟨eW⟩⟩ := γ.exists_decomposition W
    refine ⟨W, γ.of_iso eW.symm (γ.biproduct_mem 1 b hb fun j => ?_), ⟨e⟩⟩
    by_cases hg : g j = 1
    · exact hg ▸ hV j
    · have h1 : P (F.obj (V j)) :=
        γ.of_retract (F.map (b.ι j ≫ eW.inv) ≫ e.hom) (e.inv ≫ F.map (eW.hom ≫ b.π j))
          (by simp [← Functor.map_comp]) hZ
      have h0 : IsZero (F.obj (V j)) := γ.isZero_of_mem_of_mem hg (hFdeg _ _ (hV j)) h1
      refine γ.of_isZero 1 ?_
      rw [IsZero.iff_id_eq_zero]
      apply F.map_injective
      rw [CategoryTheory.Functor.map_id, Functor.map_zero]
      exact (IsZero.iff_id_eq_zero _).1 h0
  have hcent : ∀ U V : 𝒞.C, P U → P V →
      (Centralize (F.obj U) (F.obj V) ↔ Centralize U V) := by
    intro U V hU hV
    have key : F.map ((β_ U V).hom ≫ (β_ V U).hom) =
        Functor.OplaxMonoidal.δ F U V ≫
          ((β_ (F.obj V) (F.obj U)).inv ≫ (β_ (F.obj U) (F.obj V)).inv) ≫
            Functor.LaxMonoidal.μ F U V := by
      rw [← cancel_epi (Functor.LaxMonoidal.μ F U V), Functor.map_comp,
        reassoc_of% hβ U V hU hV, hβ V U hV hU]
      simp
    constructor
    · intro h
      have h' : (β_ (F.obj V) (F.obj U)).inv ≫ (β_ (F.obj U) (F.obj V)).inv = 𝟙 _ := by
        rw [← h.braiding_hom_eq_inv]
        exact (Iso.inv_comp_eq _).2 (Category.comp_id _).symm
      rw [h', Category.id_comp, Functor.Monoidal.δ_μ, ← F.map_id] at key
      exact F.map_injective key
    · intro h
      rw [h, F.map_id] at key
      have h' := congrArg (fun f => Functor.LaxMonoidal.μ F U V ≫ f ≫
        Functor.OplaxMonoidal.δ F U V) key
      simp at h'
      unfold Centralize
      calc (β_ (F.obj U) (F.obj V)).hom ≫ (β_ (F.obj V) (F.obj U)).hom
          = (β_ (F.obj U) (F.obj V)).hom ≫ (β_ (F.obj V) (F.obj U)).hom ≫
              ((β_ (F.obj V) (F.obj U)).inv ≫ (β_ (F.obj U) (F.obj V)).inv) := by
            rw [← h', Category.comp_id]
        _ = 𝟙 _ := by simp
  have hswap : centralizer P (X twoRow) ↔ centralizer P (X twoCol) := by
    constructor
    · intro h Z hZ
      obtain ⟨W, hW, ⟨e⟩⟩ := hFP Z hZ
      exact (((hcent _ _ hP2 hW).2 (h W hW)).of_iso_left iF).of_iso_right e
    · intro h W hW
      exact (hcent _ _ hP2 hW).1 ((h _ (hFdeg 1 W hW)).of_iso_left iF.symm)
  -- with a diagram of two boxes transparent the even part would be symmetric
  have hnot : ¬ centralizer P (X twoRow) := by
    intro hrow
    have hcol := hswap.1 hrow
    have : MonoidalPreadditive 𝒞.C := IsMultitensor.monoidalPreadditiveB ℂ
    obtain ⟨sA, rA, sB, rB, s, r, -, -, -, -, -, -, -, -, -, hsum⟩ := hsq.exists_retracts ℂ
    have hsquare : centralizer P (X oneBox ⊗ X oneBox) := fun Z hZ => by
      unfold Centralize
      have hpart : ∀ {T : 𝒞.C} (i : T ⟶ X oneBox ⊗ X oneBox)
          (p : X oneBox ⊗ X oneBox ⟶ T), Centralize T Z →
          (p ≫ i) ▷ Z ≫ (β_ _ Z).hom ≫ (β_ Z _).hom = (p ≫ i) ▷ Z := by
        intro T i p hT
        rw [comp_whiskerRight, Category.assoc, doubleBraiding_naturality_left, reassoc_of% hT]
      calc (β_ (X oneBox ⊗ X oneBox) Z).hom ≫ (β_ Z (X oneBox ⊗ X oneBox)).hom
          = (rA ≫ sA + rB ≫ sB + r ≫ s) ▷ Z ≫ (β_ (X oneBox ⊗ X oneBox) Z).hom ≫
              (β_ Z (X oneBox ⊗ X oneBox)).hom := by rw [hsum]; simp
        _ = (rA ≫ sA + rB ≫ sB + r ≫ s) ▷ Z := by
            simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
              hpart _ _ (hrow Z hZ), hpart _ _ (hcol Z hZ), hpart _ _ (centralize_unit_left Z)]
        _ = 𝟙 _ := by rw [hsum]; simp
    have hpow : ∀ n : ℕ, centralizer P (lpow (X oneBox) (2 * n)) := by
      intro n
      induction n with
      | zero => exact centralizer_unit P
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, lpow_succ, lpow_succ]
        exact centralizer_of_iso (α_ _ _ _).symm (centralizer_tensor ih hsquare)
    have hall : ∀ Y : 𝒞.C, P Y → centralizer P Y := by
      intro Y hY Z hZ
      obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨eY⟩⟩ := IsSemisimple.isSemisimpleObject Y
      refine Centralize.of_iso_left eY.symm (Centralize.of_isBilimit hb fun j => ?_)
      have := hS j
      have := this
      obtain ⟨k, ⟨rk⟩⟩ := exists_retract_lpow ℂ hX
        (isConnectedBelow_symplecticLabels _ _) (S j) (hS j)
      have h1 : P (S j) := γ.of_retract (b.ι j ≫ eY.inv) (eY.hom ≫ b.π j) (by simp) hY
      have hbox := hγ oneBox hX.2.1
      rw [show boxParity oneBox = Multiplicative.ofAdd 1 by decide] at hbox
      have h2 := γ.eq_of_mem_of_mem (Simple.not_isZero (S j))
        (component_of_retract_lpow γ hbox rk) h1
      have hk : (k : ZMod 2) = 0 := congrArg Multiplicative.toAdd h2
      obtain ⟨n', rfl⟩ := ((ZMod.natCast_eq_zero_iff_even).1 hk).two_dvd
      exact (hpow n' Z hZ).of_retract rk
    obtain ⟨n, hn⟩ := exists_int_FPdimCat_eq_of_symmetric ℂ (C := P.FullSubcategory)
      fun U V => P.ι.map_injective (hall U.obj U.property V.obj V.property)
    rw [FPdimCat_component_one hX γ hγ] at hn
    obtain ⟨τ, hneg, -⟩ := exists_ringEquiv_sign_separating {m}
      (fun x hx => by rwa [Finset.mem_singleton.1 hx]) (Finset.mem_singleton_self m)
    have hpos := evenPartDim_pos (18 * m + 3)
    rw [hn] at hneg hpos
    rw [sqrtSign_eq_one_of_fix _ hpos (by
      have h := trans_self_sqrt_rat τ (q := (n : ℚ)) (by exact_mod_cast hpos.le)
      rwa [Rat.cast_intCast] at h)] at hneg
    exact absurd hneg (by decide)
  -- so every transparent simple object is the unit object
  have : Simple (𝟙_ P.FullSubcategory) := simple_unit_of_isSemisimple ℂ
  refine (hasTrivialMugerCenter_iff_forall_simple ℂ).2 fun Y hYs hY => ?_
  have hYc : centralizer P Y.obj := fun Z hZ =>
    (centralize_map_iff P.ι (X := Y) (Y := ⟨Z, hZ⟩)).2 (hY ⟨Z, hZ⟩ trivial)
  obtain ⟨μ, ⟨hμ, ⟨i⟩⟩, -⟩ :=
    hX.2.2.2.2.1 Y.obj ((SemisimpleAbelian.simple_fullSubcategory_iff ℂ P Y).1 hYs)
  by_cases hbot : μ = ⊥
  · exact ⟨P.isoMk (i ≪≫ eqToIso (congrArg X hbot) ≪≫ hX.2.2.1.some.symm)⟩
  · refine absurd ?_ hnot
    rcases transparent_two_boxes_or hX hN hodd γ hγ hμ (γ.of_iso i Y.property)
      (fun Z hZ => (hYc Z hZ).of_iso_left i) hbot with h | h
    · exact h
    · exact hswap.2 h

end TensorCat.SymplecticLevel
