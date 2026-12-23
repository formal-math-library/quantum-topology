/-
A hypercovering of the punctured line by a ramified double cover.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne
import Canon.Lemmas.DeligneWeight.SheafForm.Existence
import Canon.Lemmas.FurtherTheory.Grassmannian.ClosedInterior
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Compact
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.RegularMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Constant

/-!
# The double cover of the punctured line

The map `z ↦ z²` of the projective line to itself is a double cover of the punctured line, whose two
sheets come together over infinity.  In a hypercovering with this level `0` there are points of
level `1` over infinity that fit together like the faces of a simplex, but are not the faces of a
point.

## Main results

* `FurtherNotions.exists_smoothHypercovering_matching_infty`
* `FurtherNotions.exists_matching_infty`: the same for the levels `0, 1, 2`.
* `FurtherNotions.exists_face_eq_face`: points of the last level are not determined by their faces.
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial Set Topology

namespace FurtherNotions

open ComparisonTheorems.DeligneWeight ComplexVariety WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- Homogeneous polynomials of one degree without common zeros give a regular map between projective
spaces. -/
theorem exists_isRegularPairMap_points {m n d : ℕ} (q : Fin m → MvPolynomial (Fin n) ℂ)
    (hq : ∀ j, (q j).IsHomogeneous d) (h0 : ∀ x ≠ 0, (fun j => eval x (q j)) ≠ 0) :
    ∃ g : Points n → Points m, IsRegularPairMap _ _ g ∧ ∀ W φ, W.1.1.IsCoframe φ →
      (g W).1.1.IsCoframe (rowForm fun _ : Fin 1 => fun j => eval (homogeneousCoord φ) (q j)) := by
  have hC : IsPuncturedCone ({0}ᶜ : Set (Fin n → ℂ)) :=
    ⟨fun h => h rfl, fun hc _ hx => smul_ne_zero hc hx⟩
  have hpluck {x : Fin n → ℂ} {W : Grassmannian ℂ (Fin m → ℂ) 1}
      (hW : W.IsCoframe (rowForm fun _ : Fin 1 => fun j => eval x (q j))) :
      IsPluckerMultiple (fun v => eval x (∑ j, C (v 0 j) * q j)) W :=
    ⟨_, hW, 1, fun v => by simp [pluckerCoord, rowForm, mul_comm]⟩
  have hpluck' {x : Fin n → ℂ} {W : Grassmannian ℂ (Fin m → ℂ) 0} :
      IsPluckerMultiple (fun _ => eval x (1 : MvPolynomial (Fin n) ℂ)) W :=
    ⟨_, isCoframe_fin_zero W 0, 1, fun v => by simp [pluckerCoord]⟩
  obtain ⟨g, hg, -, hgW⟩ := exists_isRegularPairMap_conePoints (κ := Unit) (T := Points m)
    (d := fun _ => d) (e := fun _ => 0) (F := fun _ v => ∑ j, C (v 0 j) * q j) (G := fun _ _ => 1)
    (C := {0}ᶜ)
    (fun _ v => .sum _ _ _ fun j _ => by simpa using (isHomogeneous_C _ (v 0 j)).mul (hq j))
    (fun _ _ => isHomogeneous_one _ _)
    (fun x hx => (Function.ne_iff.1 (h0 x hx)).elim fun j hj =>
      ⟨(), ⟨fun _ => Pi.single j 1, by simpa [Pi.single_apply] using hj⟩, 0, by simp⟩)
    fun x hx => (exists_homogeneousCoord_eq (h0 x hx)).imp fun t ht =>
      ⟨mem_univ t, fun _ => ⟨hpluck ht, hpluck'⟩⟩
  have hpts (W : Points n) : W.1 ∈ conePoints ({0}ᶜ : Set (Fin n → ℂ)) :=
    fun φ hφ => homogeneousCoord_ne_zero hφ
  refine ⟨fun W => g ⟨W.1, hpts W⟩, isRegularPairMap_comp hg
    (isRegularPairMap_inclusion fun W _ => hpts ⟨W, mem_univ W⟩), fun W φ hφ => ?_⟩
  obtain ⟨t, ht⟩ := exists_homogeneousCoord_eq (h0 _ (homogeneousCoord_ne_zero hφ))
  rw [hgW ⟨W.1, hpts W⟩ φ hφ t fun _ => ⟨hpluck ht, hpluck'⟩]
  exact ht

/-- The point of the projective line over `z` has the homogeneous coordinates `(1, z)`. -/
theorem isCoframe_inclusion (z : {z : ℂ // z ≠ 0}) :
    (inclusion z).1.1.IsCoframe (rowForm fun _ : Fin 1 => ![1, (z : ℂ)]) := by
  obtain ⟨φ, hφ⟩ := exists_isCoframe (inclusion z).1.1
  obtain ⟨h0, h1⟩ := coframe_inclusion hφ
  obtain ⟨W, hW⟩ := exists_homogeneousCoord_eq (x := ![1, (z : ℂ)]) (by simp)
  have h : IsPluckerMultiple (pluckerCoord φ) W.1 := ⟨_, hW, φ 0 (Pi.single 0 1), fun v => by
    have : φ 0 = φ 0 (Pi.single 0 1) • rowForm (fun _ : Fin 1 => ![1, (z : ℂ)]) 0 :=
      (Pi.basisFun ℂ (Fin 2)).ext fun j => by
        fin_cases j <;> simp [rowForm, h1, mul_comm]
    rw [pluckerCoord, pluckerCoord, Matrix.det_unique, Matrix.det_unique]
    exact LinearMap.congr_fun this (v 0)⟩
  obtain ⟨v, hv⟩ := hφ.exists_pluckerCoord_ne_zero
  rwa [IsPluckerMultiple.eq ⟨φ, hφ, 1, fun v => (one_mul _).symm⟩ h hv]

/-- A map of the projective line to itself is known from its values on the punctured line. -/
theorem apply_finitePoint {g : Points 2 → Points 2} (hg : IsRegularPairMap _ _ g) {u : ℂ → ℂ}
    (hu : Continuous u) (h : ∀ z ≠ 0, ∃ φ, (g (finitePoint z)).1.1.IsCoframe φ ∧
      (finitePoint (u z)).1.1.IsCoframe φ) (z : ℂ) : g (finitePoint z) = finitePoint (u z) := by
  have := t2Space_pairs (Points 2)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ))
    ((continuous_of_isRegularPairMap hg).comp continuous_finitePoint)
    (continuous_finitePoint.comp hu) fun z hz => ?_) z
  obtain ⟨φ, h, h'⟩ := h z hz
  exact Subtype.ext (Prod.ext (eq_of_isCoframe h h')
    (eq_of_isCoframe (isCoframe_fin_zero _ 0) (isCoframe_fin_zero _ 0)))

/-- The map `z ↦ z²` of the projective line. -/
theorem exists_squareMap : ∃ sq : Points 2 → Points 2, IsRegularPairMap _ _ sq ∧
    (∀ z : ℂ, sq (finitePoint z) = finitePoint (z ^ 2)) ∧
      ∀ W, sq W ∈ hyperplanes id ↔ W ∈ hyperplanes id := by
  obtain ⟨sq, hsq, hsq'⟩ := exists_isRegularPairMap_points (n := 2) (fun j : Fin 2 => X j ^ 2)
    (fun j => isHomogeneous_X_pow j 2) fun x hx h0 => hx (funext fun j => by
      simpa using congrFun h0 j)
  refine ⟨sq, hsq, apply_finitePoint hsq (continuous_pow 2) fun z hz =>
    ⟨_, hsq' _ _ (isCoframe_inclusion ⟨z, hz⟩), ?_⟩, fun W => ?_⟩
  · convert isCoframe_inclusion ⟨z ^ 2, pow_ne_zero 2 hz⟩ using 2
    funext i j
    fin_cases j <;> simp [homogeneousCoord_rowForm]
  · obtain ⟨φ, hφ⟩ := exists_isCoframe W.1.1
    refine exists_congr fun j => ?_
    rw [(hsq' W φ hφ).mem_iff, hφ.mem_iff]
    fin_cases j <;> simp [rowForm, homogeneousCoord]

/-- The map `z ↦ -z` of the projective line. -/
theorem exists_neg : ∃ neg : Points 2 → Points 2, IsRegularPairMap _ _ neg ∧
    ∀ z : ℂ, neg (finitePoint z) = finitePoint (-z) := by
  obtain ⟨neg, hneg, hneg'⟩ := exists_isRegularPairMap_points (n := 2) (d := 1) ![X 0, -X 1]
    (fun j => by
      fin_cases j
      exacts [isHomogeneous_X ℂ 0, (isHomogeneous_X ℂ 1).neg]) fun x hx h0 => hx (funext fun j => by
      fin_cases j
      exacts [by simpa using congrFun h0 0, by simpa using congrFun h0 1])
  refine ⟨neg, hneg, apply_finitePoint hneg continuous_neg fun z hz =>
    ⟨_, hneg' _ _ (isCoframe_inclusion ⟨z, hz⟩), ?_⟩⟩
  convert isCoframe_inclusion ⟨-z, neg_ne_zero.2 hz⟩ using 2
  funext i j
  fin_cases j <;> simp [homogeneousCoord_rowForm]

/-- A hypercovering of the punctured line with the double cover `z ↦ z²` as its level `0`. -/
theorem exists_doubleCover :
    ∃ (S : SmoothHypercovering ComplexVariety.puncturedLine) (f : (S.level 0).points → Points 2),
      IsRegularPairMap _ _ f ∧ Function.Bijective f ∧
        ∀ x (w : {z : ℂ // z ≠ 0}), S.toBase 0 x = w ↔ ∃ z, z ^ 2 = w.1 ∧ f x = finitePoint z := by
  obtain ⟨sq, hsq, hsqz, hends⟩ := exists_squareMap
  let ε : C(Points 2, OnePoint {z : ℂ // z ≠ 0}) :=
    collapse.comp ⟨sq, continuous_of_isRegularPairMap hsq⟩
  have hinfty : ε ⁻¹' {OnePoint.infty} = hyperplanes id := by
    ext W
    rw [← hends, ← collapse_preimage_infty]
    rfl
  have hε (z : {z : ℂ // z ≠ 0}) :
      ε (inclusion z) = (⟨z ^ 2, pow_ne_zero 2 z.2⟩ : {z : ℂ // z ≠ 0}) :=
    (congrArg collapse (hsqz z)).trans (collapse_inclusion ⟨_, _⟩)
  have hreg : ComplexVariety.puncturedLine.IsRegularOver ε := isRegularOver_collapse.comp hsq
  let s : CompactifiedLevel ComplexVariety.puncturedLine 0 :=
    { obj := CompactifiedHypercovering.projectiveLine
      toBase := ε
      isRegularOver_toBase := hreg
      isNormalCrossing := hinfty ▸ isNormalCrossing_hyperplanes Function.injective_id
      matching := {y | ε (y 0) = ε (y 1)}
      isClosedLocus := ComplexVariety.puncturedLine.isClosedLocus_eq
        (Y := fun _ => CompactifiedHypercovering.projectiveLine) 0 1 hreg ε.continuous hreg
        ε.continuous
      toBase_eq := fun y hy => Fin.forall_fin_two.2 ⟨rfl, hy.symm⟩ }
  let S : SmoothHypercovering ComplexVariety.puncturedLine := .ofLevel s (fun x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x.1 two_pos
    have hz0 : z ≠ 0 := fun h0 => x.2 (by rw [← hz, h0, zero_pow two_ne_zero])
    exact ⟨inclusion ⟨z, hz0⟩, (hε _).trans (congrArg _ (Subtype.ext hz))⟩) rfl
  -- the points over the punctured line
  have key (W : Points 2) (hW : ε W ≠ OnePoint.infty) :
      ∃ z : {z : ℂ // z ≠ 0}, inclusion z = W := by
    have : collapse W ≠ OnePoint.infty := fun h => hW (hinfty.ge (collapse_preimage_infty.le h))
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 this
    exact ⟨z, collapse_eq_coe.1 hz.symm⟩
  refine ⟨S, id, isRegularPairMap_id, Function.bijective_id, fun x w => ⟨fun h => ?_, ?_⟩⟩
  · replace h : ε x = w := h
    obtain ⟨z, hz⟩ := key x (h ▸ OnePoint.coe_ne_infty w)
    rw [← hz, hε, OnePoint.coe_eq_coe] at h
    exact ⟨z, congrArg Subtype.val h, hz.symm⟩
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := fun h0 => w.2 (by rw [← hz, h0, zero_pow two_ne_zero])
    exact (hε ⟨z, hz0⟩).trans (congrArg _ (Subtype.ext hz))

/-- Points of level `1` over infinity that fit together like the faces of a simplex need not be the
faces of a point. -/
theorem exists_smoothHypercovering_matching_infty :
    ∃ (S : SmoothHypercovering ComplexVariety.puncturedLine) (y : Fin 3 → (S.level 1).points),
      (∀ i j : Fin 2, i ≤ j → S.face 0 i (y j.succ) = S.face 0 j (y i.castSucc)) ∧
        ∀ x, ∃ i, S.face 1 i x ≠ y i := by
  obtain ⟨S, f, hf, hbij, hS⟩ := exists_doubleCover
  obtain ⟨neg, hneg, hnegz⟩ := exists_neg
  have := t2Space_pairs (Points 2)
  have := (S.level 1).isZariskiClosed.compactSpace
  -- the ends of the points of level `1`
  let a (i : Fin 2) (x : (S.level 1).points) : Points 2 := f (S.face 0 i x)
  have ha (i) : IsRegularPairMap _ _ (a i) :=
    isRegularPairMap_comp hf (S.isRegular_face 0 i)
  have hac (i) : Continuous (a i) := continuous_of_isRegularPairMap (ha i)
  have hdense (p) : Dense {s | S.toBase p s ≠ OnePoint.infty} :=
    interior_eq_empty_iff_dense_compl.1 (S.isNormalCrossing p).interior_eq_empty
  -- they are equal or opposite
  let σ (b : Bool) (W : Points 2) : Points 2 := cond b W (neg W)
  have hσ (b) : IsRegularPairMap _ _ (σ b) := b.rec hneg isRegularPairMap_id
  have hσc (b) : Continuous (σ b) := continuous_of_isRegularPairMap (hσ b)
  have hcover : ∀ x, a 0 x = σ true (a 1 x) ∨ a 0 x = σ false (a 1 x) := by
    have hclosed (b) : IsClosed {x | a 0 x = σ b (a 1 x)} :=
      isClosed_eq (hac 0) ((hσc b).comp (hac 1))
    refine fun x => ((hclosed true).union (hclosed false)).closure_subset_iff.2 (fun x hx => ?_)
      (hdense 1 x)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hx
    obtain ⟨z, hz, h⟩ := (hS _ w).1 ((S.toBase_face 0 0 x).trans hw.symm)
    obtain ⟨z', hz', h'⟩ := (hS _ w).1 ((S.toBase_face 0 1 x).trans hw.symm)
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 (hz.trans hz'.symm)).imp (fun e => ?_) fun e => ?_
    · exact h.trans ((congrArg _ e).trans h'.symm)
    · exact h.trans ((congrArg _ e).trans ((hnegz z').symm.trans (congrArg neg h'.symm)))
  obtain ⟨c, hc, hca⟩ := exists_isLocallyConstant_mem (S.level 1).isNonsingular
    (fun b => isZariskiClosedPair_eqLocus (S.level 1).isZariskiClosed (ha 0)
      (isRegularPairMap_comp (hσ b) (ha 1))) fun W hW =>
        mem_iUnion.2 ((hcover ⟨W, hW⟩).elim (fun h => ⟨true, hW, h⟩) fun h => ⟨false, hW, h⟩)
  replace hca (x) : a 0 x = σ (c x) (a 1 x) := (hca x).2
  have hne (z : ℂ) (hz : z ≠ 0) : finitePoint z ≠ finitePoint (-z) := fun h => hz <| by
    simpa [self_eq_neg] using isOpenEmbedding_inclusion.injective
      (a₁ := ⟨z, hz⟩) (a₂ := ⟨-z, neg_ne_zero.2 hz⟩) h
  -- both cases occur over infinity
  have key (b : Bool) : ∃ x, c x = b ∧ a 0 x = finitePoint 0 ∧ a 1 x = finitePoint 0 := by
    have hclosed : IsClosed (a 1 '' (c ⁻¹' {b})) :=
      ((hc.isClosed_fiber b).isCompact.image (hac 1)).isClosed
    have h0 : finitePoint 0 ∈ a 1 '' (c ⁻¹' {b}) := by
      refine hclosed.closure_subset_iff.2 ?_ (image_closure_subset_closure_image
        continuous_finitePoint ⟨0, dense_compl_singleton (0 : ℂ) 0, rfl⟩)
      rintro _ ⟨z, hz, rfl⟩
      have hz : z ≠ 0 := hz
      obtain ⟨u, hu⟩ := hbij.surjective (finitePoint z)
      obtain ⟨v, hv⟩ := hbij.surjective (σ b (finitePoint z))
      have hu' := (hS u ⟨z ^ 2, pow_ne_zero 2 hz⟩).2 ⟨z, rfl, hu⟩
      have hv' := (hS v ⟨z ^ 2, pow_ne_zero 2 hz⟩).2 (by
        cases b
        exacts [⟨-z, neg_sq z, hv.trans (hnegz z)⟩, ⟨z, rfl, hv⟩])
      obtain ⟨x, hx⟩ := S.exists_face_zero_eq ![v, u] (hv'.trans hu'.symm)
        (ne_of_eq_of_ne hv' (OnePoint.coe_ne_infty _))
      have h0 : a 0 x = σ b (finitePoint z) := (congrArg f (hx 0)).trans hv
      have h1 : a 1 x = finitePoint z := (congrArg f (hx 1)).trans hu
      refine ⟨x, ?_, h1⟩
      have h := hca x
      rw [h0, h1] at h
      by_contra hb
      rcases Bool.eq_false_or_eq_true b with rfl | rfl
      · rw [mem_preimage, mem_singleton_iff, Bool.not_eq_true] at hb
        rw [hb] at h
        exact hne z hz (h.trans (hnegz z))
      · rw [mem_preimage, mem_singleton_iff, Bool.not_eq_false] at hb
        rw [hb] at h
        exact hne z hz (h.symm.trans (hnegz z))
    obtain ⟨x, hx, h1⟩ := h0
    refine ⟨x, hx, ?_, h1⟩
    rw [hca, h1]
    cases c x
    exacts [(hnegz 0).trans (congrArg _ neg_zero), rfl]
  obtain ⟨x₁, hx₁, h₁⟩ := key true
  obtain ⟨x₂, hx₂, h₂⟩ := key false
  let y : Fin 3 → (S.level 1).points := ![x₁, x₁, x₂]
  have hy (i k) : a i (y k) = finitePoint 0 := by
    fin_cases i <;> fin_cases k
    exacts [h₁.1, h₁.1, h₂.1, h₁.2, h₁.2, h₂.2]
  refine ⟨S, y, fun i j _ => hbij.injective ((hy i _).trans (hy j _).symm), fun x => ?_⟩
  by_contra! hx
  -- a point over the punctured line whose faces have the same kinds
  let e (i : Fin 3) := S.face 1 i
  have he (i) : IsLocallyConstant (c ∘ e i) :=
    hc.comp_continuous (S.face 1 i).continuous
  obtain ⟨x', ⟨⟨h0, h1⟩, h2⟩, hx'⟩ := (hdense 2).inter_open_nonempty _
    ((((he 0).isOpen_fiber true).inter ((he 1).isOpen_fiber true)).inter
      ((he 2).isOpen_fiber false)) ⟨x, ⟨(congrArg c (hx 0)).trans hx₁,
        (congrArg c (hx 1)).trans hx₁⟩, (congrArg c (hx 2)).trans hx₂⟩
  have h0 : a 0 (e 0 x') = a 1 (e 0 x') := (hca _).trans (congrArg (σ · _) h0)
  have h1 : a 0 (e 1 x') = a 1 (e 1 x') := (hca _).trans (congrArg (σ · _) h1)
  have h2 : a 0 (e 2 x') = neg (a 1 (e 2 x')) := (hca _).trans (congrArg (σ · _) h2)
  have hface (i j : Fin 2) (hij : i ≤ j) : a i (e j.succ x') = a j (e i.castSucc x') :=
    congrArg f (S.face_face 0 i j hij x')
  have hneg : a 1 (e 0 x') = neg (a 1 (e 0 x')) := calc
    _ = a 0 (e 2 x') := (hface 0 1 (by decide)).symm
    _ = neg (a 1 (e 1 x')) := h2.trans (congrArg neg (hface 1 1 le_rfl))
    _ = neg (a 1 (e 0 x')) := congrArg neg (h1.symm.trans ((hface 0 0 le_rfl).trans h0))
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hx'
  obtain ⟨z, hz, h⟩ := (hS _ w).1 ((S.toBase_face 0 1 (e 0 x')).trans
    ((S.toBase_face 1 0 x').trans hw.symm))
  have hz0 : z ≠ 0 := fun h0 => w.2 (by rw [← hz, h0, zero_pow two_ne_zero])
  exact hne z hz0 (h.symm.trans (hneg.trans ((congrArg neg h).trans (hnegz z))))

/-- The same for hypercoverings with the levels `0, 1, 2` only. -/
theorem exists_matching_infty :
    ∃ (H : CompactifiedHypercovering ComplexVariety.puncturedLine 2)
      (y : Fin 3 → (H.levels.obj 1).points),
      (∀ i j : Fin 2, i ≤ j → H.levels.face 0 (by decide) i (y j.succ) =
        H.levels.face 0 (by decide) j (y i.castSucc)) ∧
        ∀ x, ∃ i, H.levels.face 1 (by decide) i x ≠ y i :=
  let ⟨S, y, hy, h⟩ := exists_smoothHypercovering_matching_infty
  ⟨S.truncate 2, y, hy, h⟩

/-- A hypercovering of the punctured line whose last level is the double cover `z ↦ z²` of the
others: two points of it that lie over the punctured line can have the same faces. -/
theorem exists_face_eq_face (r : ℕ) :
    ∃ (H : CompactifiedHypercovering ComplexVariety.puncturedLine (r + 1))
      (y y' : (H.levels.obj (Fin.last (r + 1))).points), y ≠ y' ∧
        H.toBase _ y ≠ OnePoint.infty ∧
          ∀ i, H.levels.face r (Nat.lt_succ_self _) i y =
            H.levels.face r (Nat.lt_succ_self _) i y' := by
  obtain ⟨sq, hsq, hsqz, hends⟩ := exists_squareMap
  -- the map of the level `p` to the line
  let m (p : ℕ) : Points 2 → Points 2 := if p = r + 1 then sq else id
  have hm (p) : IsRegularPairMap _ _ (m p) := by
    by_cases h : p = r + 1
    · simpa only [m, if_pos h] using hsq
    · simpa only [m, if_neg h] using isRegularPairMap_id
  have hmc (p) : Continuous (m p) := continuous_of_isRegularPairMap (hm p)
  have hm0 {p} (hp : p < r + 1) : m p = id := if_neg hp.ne
  have hinfty (p) : (collapse ∘ m p) ⁻¹' {OnePoint.infty} = hyperplanes id := by
    rw [preimage_comp, collapse_preimage_infty]
    by_cases h : p = r + 1
    · ext W
      simpa only [m, if_pos h, mem_preimage] using hends W
    · simp only [m, if_neg h, preimage_id]
  have hcover (p) {W} (hW : collapse W ≠ OnePoint.infty) : ∃ x, m p x = W := by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hW
    rw [← collapse_eq_coe.1 hz.symm]
    by_cases h : p = r + 1
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z.1 two_pos
      exact ⟨finitePoint w, by simpa only [m, if_pos h, hw] using hsqz w⟩
    · exact ⟨_, congrFun (if_neg h) _⟩
  have hinj {W W'} (h : collapse W = collapse W') (h0 : collapse W ≠ OnePoint.infty) : W = W' := by
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 h0
    rw [← collapse_eq_coe.1 hx.symm, ← collapse_eq_coe.1 (h.symm.trans hx.symm)]
  have hm1 {p} (hp : p < r + 1) (W) : (collapse ∘ m p) W = collapse W :=
    congrArg collapse (congrFun (hm0 hp) W)
  let H : CompactifiedHypercovering ComplexVariety.puncturedLine (r + 1) :=
    { levels :=
        { obj _ := CompactifiedHypercovering.projectiveLine
          face p _ _ := m (p + 1)
          isRegular_face p _ _ := hm (p + 1)
          continuous_face p _ _ := hmc (p + 1)
          face_face _ _ _ _ _ _ := rfl
          toBase _ _ := point
          isRegular_toBase _ := isRegularPairMap_pointPair _
          continuous_toBase _ := continuous_const
          toBase_face _ _ _ _ := rfl }
      toBase p := collapse ∘ m p
      isRegularMap_toBase p := (isRegularMap_ofPair_iff _).2 (isRegularOver_collapse.comp (hm p))
      continuous_toBase p := collapse.continuous.comp (hmc p)
      toBase_face p hp i x := hm1 (Nat.lt_of_succ_lt_succ hp) _
      isNormalCrossing p := (hinfty p).symm ▸ isNormalCrossing_hyperplanes Function.injective_id
      exists_toBase_eq x := ⟨inclusion x, (hm1 r.succ_pos _).trans (collapse_inclusion x)⟩
      exists_face_zero_eq h y h01 h0 := by
        have h0' := ne_of_eq_of_ne (hm1 r.succ_pos (y 0)).symm h0
        refine (hcover 1 h0').imp fun x hx i => ?_
        fin_cases i
        · exact hx
        · exact hx.trans (hinj (((hm1 r.succ_pos _).symm.trans h01).trans (hm1 r.succ_pos _)) h0')
      exists_face_succ_eq p h y hy h0 := by
        have hp : p + 1 < r + 1 := Nat.lt_of_succ_lt_succ h
        refine (hcover (p + 2) (ne_of_eq_of_ne (hm1 hp (y 0)).symm h0)).imp fun x hx i => ?_
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact hx
        · have := hy 0 i (Fin.zero_le _)
          exact hx.trans ((congrFun (hm0 hp) _).symm.trans
            (this.symm.trans (congrFun (hm0 hp) _))) }
  have hlast : m (r + 1) = sq := if_pos rfl
  refine ⟨H, finitePoint 1, finitePoint (-1), fun h => ?_, ?_, fun i => ?_⟩
  · have := isOpenEmbedding_inclusion.injective (a₁ := ⟨1, one_ne_zero⟩)
      (a₂ := ⟨-1, neg_ne_zero.2 one_ne_zero⟩) h
    norm_num at this
  · change collapse (m (r + 1) (finitePoint 1)) ≠ OnePoint.infty
    rw [hlast, hsqz]
    exact ne_of_eq_of_ne (collapse_inclusion ⟨1 ^ 2, by norm_num⟩) (OnePoint.coe_ne_infty _)
  · change m (r + 1) (finitePoint 1) = m (r + 1) (finitePoint (-1))
    rw [hlast, hsqz, hsqz, neg_sq]

end FurtherNotions
