/-
Morphisms from Young objects to rows of labelled points respect the degree modulo the rank.
-/
import Canon.Lemmas.Homfly.SUNSkein.VerlindeEquivalence
import Canon.Lemmas.Homfly.SUNSkein.WordRetract
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.DoubleBraidingScalar
import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.TensorCat.UniversalGrading.MonodromyScalar
import Canon.Lemmas.VerlindeSL.CurrentGrading

/-!
# The degree of a row modulo `N`

In the Verlinde category the simple current has a scalar double braiding with every object that
comes from a row of signed labelled points: the power, by the degree of the row, of a primitive
`N`-th root of unity.

* `Homfly.SUNSkeinCategory.young_hom_signedRow_eq_zero`: at the parameters of level `K` every
  morphism from the object of a diagram of `Γ_{N,K}` to a row of another degree modulo `N` is zero.
* `Homfly.SUNSkeinCategory.sum_rows_iff_sum_young`: so the direct sums of rows of degree divisible
  by `N` are the direct sums of the diagrams of `Γ_{N,K}` with a multiple of `N` cells.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl YoungDiagram VerlindeSL

universe w v u

noncomputable section

namespace TensorCat

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- If the double braiding of `X` with `Y` is the non-zero scalar `a`, that of a right dual of `X`
with `Y` is `a⁻¹`. -/
theorem doubleBraiding_of_exactPairing_of_smul {X X' Y : C} [ExactPairing X X'] {a : k}
    (ha : a ≠ 0) (h : (β_ X Y).hom ≫ (β_ Y X).hom = a • 𝟙 (X ⊗ Y)) :
    (β_ X' Y).hom ≫ (β_ Y X').hom = a⁻¹ • 𝟙 (X' ⊗ Y) := by
  have key : (α_ X X' Y).inv ≫ ((β_ (X ⊗ X') Y).hom ≫ (β_ Y (X ⊗ X')).hom) ≫ (α_ X X' Y).hom =
      a • X ◁ ((β_ X' Y).hom ≫ (β_ Y X').hom) := by
    rw [doubleBraiding_tensor_of_scalar h, Linear.smul_comp, Linear.comp_smul]
    simp
  have hu : (β_ (𝟙_ C) Y).hom ≫ (β_ Y (𝟙_ C)).hom = 𝟙 _ := centralize_unit_left Y
  have hn := doubleBraiding_naturality_left (η_ X X') Y
  have h2 : a • (η_ X X' ▷ Y ≫ (α_ X X' Y).hom ≫ X ◁ ((β_ X' Y).hom ≫ (β_ Y X').hom)) =
      η_ X X' ▷ Y ≫ (α_ X X' Y).hom := by
    rw [← Linear.comp_smul, ← Linear.comp_smul, ← key, Iso.hom_inv_id_assoc, Category.assoc,
      reassoc_of% hn, reassoc_of% hu]
  apply (tensorLeftHomEquiv Y X X' (X' ⊗ Y)).injective
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  rw [← inv_smul_smul₀ ha (η_ X X' ▷ Y ≫ (α_ X X' Y).hom ≫
    X ◁ ((β_ X' Y).hom ≫ (β_ Y X').hom)), h2]
  simp [MonoidalLinear.whiskerLeft_smul]

omit [BraidedCategory C] [Linear k C] [MonoidalLinear k C] in
/-- Tensoring on the left with an invertible object kills only zero morphisms. -/
theorem IsInvertible.eq_zero_of_whiskerLeft {J R S : C} (hJ : IsInvertible J) {g : R ⟶ S}
    (h : J ◁ g = 0) : g = 0 := by
  obtain ⟨Y, -, ⟨e⟩⟩ := (exists_exactPairing_isIso_iff J).1 hJ
  have h1 : (Y ⊗ J) ◁ g = 0 := by simp [h]
  have h2 : (𝟙_ C) ◁ g = 0 := by
    rw [← cancel_epi (e.hom ▷ R), ← whisker_exchange, h1, zero_comp, comp_zero]
  rwa [id_whiskerLeft, ← cancel_mono (λ_ S).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, zero_comp, ← cancel_epi (λ_ R).inv, Iso.inv_hom_id_assoc, comp_zero] at h2

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A morphism between objects with different scalar double braidings with `J` dies when `J` is
tensored on. -/
theorem whiskerLeft_eq_zero_of_smul {J R S : C} {a b : k}
    (hR : (β_ J R).hom ≫ (β_ R J).hom = a • 𝟙 (J ⊗ R))
    (hS : (β_ J S).hom ≫ (β_ S J).hom = b • 𝟙 (J ⊗ S)) (hne : a ≠ b) (g : R ⟶ S) :
    J ◁ g = 0 := by
  have h := doubleBraiding_naturality_right J g
  rw [hS, ← Category.assoc (β_ J R).hom, hR, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
    Category.id_comp] at h
  have h2 : (b - a) • J ◁ g = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne.symm)

end

end TensorCat

namespace Homfly.SUNSkeinCategory

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory
  Idempotents.Karoubi.rightRigidCategory

/-- A labelled point is a retract of as many boxes as its label has cells. -/
theorem nonempty_retract_young_tensorPow {k : Type w} [Field k] {N : ℕ} (x s : kˣ)
    (μ : completionLabels s) :
    Nonempty (Retract (young (k := k) (N := N) x s μ.1)
      (BraidRep.tensorPow (young (k := k) (N := N) x s (boxLabel s).1) μ.1.cells.card)) := by
  let X : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
  let T := Idempotents.toKaroubi (CouponSkeinCategory k N x s)
  let n := μ.1.cells.card
  let Q : completedCouponSkein k N x s := TensorCat.idempotentCompletion.mk
    (BraidRep.tensorPow X n) (youngMorphism x s X μ.1)
    (youngMorphism_comp_self_of_mem x s X (CouponSkeinCategory.map_crossing x s) μ.2)
  let r : Retract Q (T.obj (BraidRep.tensorPow X n)) :=
    { i := Idempotents.Karoubi.decompId_i Q
      r := Idempotents.Karoubi.decompId_p Q
      retract := (Idempotents.Karoubi.decompId Q).symm }
  obtain ⟨e⟩ := nonempty_boxImage_iso (k := k) (N := N) x s (sunNegligibleIdeal k N x s)
    (μ := (boxLabel s).1)
    (show (YoungDiagram.ofRowLens [1] (by decide)).cells.card = 1 by decide)
    (youngMorphism_comp_self_of_mem x s _ (CouponSkeinCategory.map_crossing x s) (boxLabel s).2)
  let P := isLabelled k N x s
  have hμ : young (k := k) (N := N) x s μ.1 =
      (⟨labelledPoint k N x s μ, signedRows_self _ _⟩ : P.FullSubcategory) := by
    exact dif_pos μ.2
  have hb : young (k := k) (N := N) x s (boxLabel s).1 =
      (⟨labelledPoint k N x s (boxLabel s), signedRows_self _ _⟩ : P.FullSubcategory) := by
    exact dif_pos (boxLabel s).2
  rw [hμ, hb]
  let B : P.FullSubcategory := ⟨labelledPoint k N x s (boxLabel s), signedRows_self _ _⟩
  let f : labelledPoint k N x s (boxLabel s) ≅ (completedClass x s).obj (T.obj X) := e
  let g : BraidRep.tensorPow ((completedClass x s).obj (T.obj X)) n ≅
      (completedClass x s).obj (T.obj (BraidRep.tensorPow X n)) :=
    BraidRep.tensorPowIso (completedClass x s) (T.obj X) n ≪≫
      (completedClass x s).mapIso (BraidRep.tensorPowIso T X n)
  let r' : Retract (labelledPoint k N x s μ) (P.ι.obj (BraidRep.tensorPow B n)) :=
    (r.map (completedClass x s)).trans (Retract.ofIso (g.symm ≪≫
      (BraidRep.tensorPowCongr f n).symm ≪≫ BraidRep.tensorPowIso P.ι B n))
  exact ⟨{ i := P.homMk r'.i, r := P.homMk r'.r, retract := P.hom_ext r'.retract }⟩

variable {N K : ℕ} {x s : ℂˣ}

/-- **A morphism from the object of a diagram to a row of another degree modulo `N` is zero.**
The degree of a row counts the cells of its labels, with a minus sign at downward points. -/
theorem young_hom_signedRow_eq_zero (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ : YoungDiagram} (hμ : μ ∈ admissible N K)
    (l : List (completionLabels s × Bool))
    (hl : ¬(N : ℤ) ∣
      (l.map fun p => if p.2 then -(p.1.1.cells.card : ℤ) else (p.1.1.cells.card : ℤ)).sum -
        μ.cells.card)
    (f : young (k := ℂ) (N := N) x s μ ⟶
      signedRow (fun ν : completionLabels s => young (k := ℂ) (N := N) x s ν.1) l) :
    f = 0 := by
  have hx' : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) := IsPrimitiveRoot.coe_units_iff.2 hx
  have hc : (x : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hxs, Units.inv_mul]
  have hnl : N < N + K := by omega
  have hq : (s : ℂ) = ((x : ℂ) ^ N)⁻¹ := eq_inv_of_mul_eq_one_right hc
  have hl' : orderOf (s ^ 2) = N + K :=
    orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx' hq
  let _ := Ver.braided hc
  have hFV : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  obtain ⟨hRig⟩ := hFV.rigid
  let _ : RightRigidCategory (Ver s N).1 := hRig.toRightRigidCategory
  have := hFV.monoidalPreadditiveB
  have := Ver.isIdempotentComplete s N
  obtain ⟨P, hP, hidem, F, hFb, hFa, hFl, hFe, -, hFy, -, hFbox⟩ :=
    exists_verlindeEquivalence hN hK hx' hc
  let E : SUNSkeinCategory ℂ N x s ⥤
      TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s) :=
    TensorCat.additiveCompletion.embedding _
  let _ : E.Braided := Mat_.embeddingBraided (C := (SUNSkeinCategory ℂ N x s).carrier)
  have : E.Faithful := inferInstanceAs (Mat_.embedding _).Faithful
  have : E.Additive := inferInstanceAs (Mat_.embedding _).Additive
  let H := E ⋙ F
  have hγ : (x : ℂ) * (↑s⁻¹ : ℂ) ≠ 0 := mul_ne_zero x.ne_zero (Units.ne_zero _)
  have hγx : (x : ℂ) * (↑s⁻¹ : ℂ) * s = x := by rw [mul_assoc, Units.inv_mul, mul_one]
  have hβ := Ver.braiding_vectorObj hc
    (one_add_sq_ne_zero_of_orderOf hl' (show 2 < N + K by omega) : 1 + (s : ℂ) ^ 2 ≠ 0)
  have ha := isPrimitiveRoot_currentScalar hN hnl hx' hγx hq
  set a := currentScalar s N (N + K) ((x : ℂ) * (↑s⁻¹ : ℂ))
  have ha0 : a ≠ 0 := ha.ne_zero (by omega)
  let J := Ver.current P hN
  let G : ℤ → (Ver s N).1 → Prop := fun d Z =>
    (β_ J Z).hom ≫ (β_ Z J).hom = a ^ d • 𝟙 (J ⊗ Z)
  have hiso : ∀ {d Z Z'}, (Z ≅ Z') → G d Z → G d Z' := fun e h =>
    TensorCat.doubleBraiding_eq_smul_of_iso (Iso.refl J) e h
  have htens : ∀ {d d' Z Z'}, G d Z → G d' Z' → G (d + d') (Z ⊗ Z') := fun {d d' Z Z'} h h' => by
    show _ = a ^ (d + d') • _
    rw [zpow_add₀ ha0]
    exact TensorCat.doubleBraiding_tensor_right_of_smul h h'
  have hunit : G 0 (𝟙_ (Ver s N).1) := by
    show _ = a ^ (0 : ℤ) • _
    rw [zpow_zero, one_smul]
    exact TensorCat.centralize_unit_right J
  have hvec : G 1 (Ver.vectorObj s N) := by
    show _ = a ^ (1 : ℤ) • _
    rw [zpow_one]
    exact Ver.doubleBraiding_current (P := P) hN hl' hnl hidem _ hβ
  have hbox : (boxLabel s).1.colLen 1 = 0 ∧ (boxLabel s).1.cells.card = 1 := by
    refine ⟨Nat.eq_zero_of_not_pos fun h => ?_,
      show (YoungDiagram.ofRowLens [1] (by decide)).cells.card = 1 by decide⟩
    have h' : ((0, 1) : ℕ × ℕ) ∈ (boxLabel s).1 := YoungDiagram.mem_iff_lt_colLen.2 h
    simp [boxLabel, YoungDiagram.mem_ofRowLens] at h'
  obtain ⟨eb⟩ := hFbox _ hbox.1 hbox.2
  have hpow : ∀ n : ℕ, G n (BraidRep.tensorPow (Ver.vectorObj s N) n) := fun n => by
    induction n with
    | zero => exact hunit
    | succ n ih =>
      rw [Nat.cast_succ, add_comm]
      exact htens hvec ih
  have hlabel : ∀ ν : completionLabels s,
      G ν.1.cells.card (H.obj (young (k := ℂ) (N := N) x s ν.1)) := fun ν => by
    obtain ⟨r⟩ := nonempty_retract_young_tensorPow (k := ℂ) (N := N) x s ν
    exact TensorCat.doubleBraiding_of_retract_of_smul (r.map H)
      (hiso ((BraidRep.tensorPowCongr eb.symm _).trans (BraidRep.tensorPowIso H _ _))
        (hpow _))
  have hdual : ∀ {d} {Z : SUNSkeinCategory ℂ N x s}, G d (H.obj Z) →
      G (-d) (H.obj (Zᘁ : SUNSkeinCategory ℂ N x s)) := fun {d Z} h => by
    let _ : ExactPairing (H.obj Z) (H.obj (Zᘁ : SUNSkeinCategory ℂ N x s)) :=
      Functor.Monoidal.mapExactPairing H Z (Zᘁ : SUNSkeinCategory ℂ N x s)
    show _ = a ^ (-d) • _
    rw [zpow_neg]
    exact TensorCat.doubleBraiding_swap_of_smul (TensorCat.doubleBraiding_of_exactPairing_of_smul
      (zpow_ne_zero d ha0) (TensorCat.doubleBraiding_swap_of_smul h))
  have hrow : ∀ l : List (completionLabels s × Bool),
      G (l.map fun p => if p.2 then -(p.1.1.cells.card : ℤ) else (p.1.1.cells.card : ℤ)).sum
        (H.obj (signedRow (fun ν : completionLabels s => young (k := ℂ) (N := N) x s ν.1) l)) := by
    intro l
    induction l with
    | nil => exact hiso (Functor.Monoidal.εIso H) hunit
    | cons p l ih =>
      refine hiso (Functor.Monoidal.μIso H _ _) (List.sum_cons (α := ℤ) ▸ htens ?_ ih)
      obtain ⟨ν, b⟩ := p
      cases b
      · exact hlabel ν
      · exact hdual (hlabel ν)
  obtain ⟨eμ⟩ := hFy μ hμ
  have hμG : G μ.cells.card (H.obj (young (k := ℂ) (N := N) x s μ)) := by
    refine hiso eμ.symm ?_
    show _ = a ^ (μ.cells.card : ℤ) • _
    rw [zpow_natCast]
    exact Ver.doubleBraiding_current_T hN hl' hnl hidem _ hβ _
      (Alc.ofReduced μ (mem_reduced_of_admissible hμ).1 (mem_reduced_of_admissible hμ).2)
  refine H.map_injective ((TensorCat.IsInvertible.eq_zero_of_whiskerLeft
    (Ver.isInvertible_current (P := P) hN hl' hnl hidem _ hγ hβ hP)
    (TensorCat.whiskerLeft_eq_zero_of_smul hμG (hrow l) (fun h => hl ?_) _)).trans
      (Functor.map_zero H _ _).symm)
  rw [← ha.zpow_eq_one_iff_dvd, zpow_sub₀ ha0, h, div_self (h ▸ zpow_ne_zero _ ha0)]

/-- **The direct sums of rows of degree divisible by `N` are the direct sums of the diagrams of
`Γ_{N,K}` with a multiple of `N` cells.** -/
theorem sum_rows_iff_sum_young (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K)))
    (X : (TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)).carrier) :
    (∃ (n : ℕ) (l : Fin n → {l : List (completionLabels s × Bool) // (N : ℤ) ∣
        (l.map fun p => if p.2 then -(p.1.1.cells.card : ℤ) else (p.1.1.cells.card : ℤ)).sum}),
      ∃ b : Bicone fun i =>
        (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj
          (signedRow (fun ν : completionLabels s => young (k := ℂ) (N := N) x s ν.1) (l i).1),
        Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X)) ↔
    ∃ (n : ℕ) (f : Fin n → ({μ | μ ∈ admissible N K ∧ N ∣ μ.cells.card} : Set YoungDiagram)),
      ∃ b : Bicone fun i =>
        (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj
          (young x s (f i).1),
        Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X) := by
  have hx' : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) := IsPrimitiveRoot.coe_units_iff.2 hx
  have hc : (x : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hxs, Units.inv_mul]
  have hnl : N < N + K := by omega
  have hl' : orderOf (s ^ 2) = N + K :=
    orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx' (eq_inv_of_mul_eq_one_right hc)
  constructor
  · rintro ⟨n, l, b, ⟨hb⟩, ⟨eX⟩⟩
    let _ := Ver.braided hc
    have hFV : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
    obtain ⟨hRig⟩ := hFV.rigid
    let hR : RightRigidCategory (Ver s N).1 := hRig.toRightRigidCategory
    have := TensorCat.IsLocallyFinite.hasFiniteBiproducts ℂ (Ver s N).1
    obtain ⟨P, hP, hidem, F, hFb, hFa, -, hFe, -, hFy, -, -⟩ :=
      exists_verlindeEquivalence hN hK hx' hc
    obtain ⟨hsimple, -, hdec, -⟩ := Ver.reducedObj_spec hN hl' hnl hc hR hP hidem
    obtain ⟨m, S, c, ⟨hc'⟩, ⟨e⟩⟩ := hdec (F.obj X)
    have hmem : ∀ i, (S i).1 ∈ admissible N K := fun i =>
      ⟨(S i).2.2.trans (Nat.add_sub_cancel_left N K).le, (S i).2.1⟩
    let E := TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)
    let V := fun i => E.obj (young (k := ℂ) (N := N) x s (S i).1)
    let φ : X ≅ ⨁ V := F.preimageIso (e ≪≫ biproduct.uniqueUpToIso _ hc' ≪≫
      biproduct.mapIso (fun i => (hFy _ (hmem i)).some.symm) ≪≫ (F.mapBiproduct V).symm)
    have hd : ∀ i, N ∣ (S i).1.cells.card := fun i => by
      by_contra hd
      have hz : ∀ j (g : V i ⟶ E.obj (signedRow
          (fun ν : completionLabels s => young (k := ℂ) (N := N) x s ν.1) (l j).1)), g = 0 := by
        intro j g
        obtain ⟨g', rfl⟩ := (show (Mat_.embedding (SUNSkeinCategory ℂ N x s).carrier).Full from
          inferInstance).map_surjective g
        rw [young_hom_signedRow_eq_zero hN hK hxs hx (hmem i) (l j).1
          (fun h => hd (Int.natCast_dvd_natCast.1 ((dvd_sub_right (l j).2).1 h))) g']
        exact (Mat_.embedding (SUNSkeinCategory ℂ N x s).carrier).map_zero _ _
      have h0 : biproduct.ι V i ≫ φ.inv = 0 := by
        rw [← cancel_mono eX.inv, zero_comp, ← Category.comp_id (_ ≫ eX.inv), ← IsBilimit.total hb,
          Preadditive.comp_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hz j (_ ≫ b.π j), zero_comp]
      have hid : 𝟙 (V i) = 0 := by
        rw [← biproduct.ι_π_self V i, ← Category.comp_id (biproduct.ι V i), ← φ.inv_hom_id,
          ← Category.assoc, h0, zero_comp, zero_comp]
      have := hsimple (S i)
      refine id_nonzero (Ver.reducedObj P (S i)) ?_
      rw [← (hFy _ (hmem i)).some.inv_hom_id]
      show (hFy _ (hmem i)).some.inv ≫ (hFy _ (hmem i)).some.hom = 0
      rw [← Category.id_comp (hFy _ (hmem i)).some.hom, ← F.map_id, hid, F.map_zero, zero_comp,
        comp_zero]
    exact ⟨m, fun i => ⟨(S i).1, hmem i, hd i⟩, biproduct.bicone V, ⟨biproduct.isBilimit V⟩,
      ⟨φ.symm⟩⟩
  · rintro ⟨n, f, b, ⟨hb⟩, ⟨e⟩⟩
    have hlab : ∀ i, (f i).1 ∈ completionLabels s := fun i => mem_completionLabels_of_reduced hl'
      (f i).2.1.2 (by rw [Nat.add_sub_cancel_left]; exact (f i).2.1.1)
    obtain ⟨b', hb', hpt⟩ := TensorCat.exists_bicone_of_iso
      (G := fun i => (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj
        (signedRow (fun ν : completionLabels s => young (k := ℂ) (N := N) x s ν.1)
          [(⟨(f i).1, hlab i⟩, false)]))
      (fun i => (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).mapIso
        (ρ_ _).symm) b hb
    exact ⟨n, fun i => ⟨[(⟨(f i).1, hlab i⟩, false)],
      by simpa using Int.natCast_dvd_natCast.2 (f i).2.2⟩, b', hb', ⟨eqToIso hpt ≪≫ e⟩⟩

end Homfly.SUNSkeinCategory

end
