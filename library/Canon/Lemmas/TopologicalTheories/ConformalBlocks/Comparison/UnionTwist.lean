/-
A modular functor with the morphisms and glueing of the vacua and asymmetric disjoint unions.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.ComponentExtension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Rank

/-!
# Disjoint unions twisted by charges

An odd function of the labels gives each labelled surface a charge which morphisms and glueings
keep and disjoint unions add.  Multiplying the isomorphism of the disjoint union of `X` and `Y`
by `2 ^ (u X * v Y)`, for two charges `u` and `v`, gives a modular functor with the same
morphisms and glueing isomorphisms.  For `sl(3)` at level two the two orders of two spheres with
three points get different scalars, so morphisms and sewing alone do not make the exchange of
two summands exchange the factors.

## Main results

* `FarTopology.ConformalBlocks.UnionTwist.unionTwist`: the twisted functor.
* `FarTopology.ConformalBlocks.UnionTwist.exists_not_hasSymmetricUnion`: morphisms and sewing
  without symmetric unions.
-/

noncomputable section

open CategoryTheory CFT BordismB BordismB.MarkedSurface
open _root_.ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold

namespace FarTopology.ConformalBlocks.UnionTwist

section General

variable {Λ : Type} [LabelSet Λ]

/-- The sum of the values of a function on the labels of the marked points. -/
def charge (w : Λ → ℤ) (X : Labeled Λ) : ℤ :=
  ∑ p : X.toMarkedSurface.points, w (X.label p)

/-- A function on labels which changes sign under the involution. -/
def IsOdd (w : Λ → ℤ) : Prop :=
  ∀ μ, w (LabelSet.dual μ) = -w μ

omit [LabelSet Λ] in
/-- Morphisms keep the charge. -/
theorem charge_eq_of_hom (w : Λ → ℤ) {X Y : Labeled Λ} (f : X ⟶ Y) : charge w X = charge w Y := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  refine Fintype.sum_bijective (fun p : X.toMarkedSurface.points =>
    (⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ : Y.toMarkedSurface.points))
    ⟨fun p q h => Subtype.ext (φ.1.injective (congrArg Subtype.val h)), fun q => ?_⟩ _ _
    fun p => congrArg w (f.preservesLabels φ hφ p).symm
  obtain ⟨a, ha⟩ := φ.1.surjective q
  exact ⟨⟨a, (φ.2.apply_mem_points_iff a).1 (ha ▸ q.2)⟩, Subtype.ext ha⟩

omit [LabelSet Λ] in
/-- Disjoint unions add the charges. -/
theorem charge_sum (w : Λ → ℤ) (X Y : Labeled Λ) :
    charge w (X.sum Y) = charge w X + charge w Y := by
  have h : Function.Bijective (Sum.elim (sumInl X.toMarkedSurface Y.toMarkedSurface)
      (sumInr X.toMarkedSurface Y.toMarkedSurface)) := by
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) e
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective (congrArg Subtype.val e)))
      · exact absurd (congrArg Subtype.val e) Sum.inl_ne_inr
      · exact absurd (congrArg Subtype.val e) Sum.inr_ne_inl
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective (congrArg Subtype.val e)))
    · rintro ⟨(a | b), hp⟩
      exacts [⟨.inl ⟨a, Finset.inl_mem_disjSum.1 hp⟩, rfl⟩,
        ⟨.inr ⟨b, Finset.inr_mem_disjSum.1 hp⟩, rfl⟩]
  exact ((Fintype.sum_bijective _ h _ (fun p => w ((X.sum Y).label p))
    fun _ => rfl).symm.trans (Fintype.sum_sum_type _)).trans rfl

open Classical in
/-- Glueing keeps an odd charge. -/
theorem charge_glue {w : Λ → ℤ} (hw : IsOdd w) {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ) :
    charge w (Labeled.mk S (G.label l μ)) = charge w (Labeled.mk S' l) := by
  have hne : p ≠ q := G.isGlueingMap.1
  have hc : ∀ y : S'.points, G.collapse y ∈ ({(p : S.surface.carrier), ↑q}ᶜ : Set _) ∧
      G.collapse y ∈ S.points := fun y =>
    have h := (G.mem_points_iff y).1 y.2
    ⟨G.bijOn_collapse.mapsTo h.1, h.2⟩
  show ∑ x, w (G.label l μ x) = ∑ y, w (l y)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ q⟩),
    G.label_left, G.label_right, hw, add_neg_cancel_left]
  refine (Finset.sum_bij (fun (y : S'.points) _ => (⟨G.collapse y, (hc y).2⟩ : S.points))
    (fun y _ => ?_) (fun y _ z _ h => ?_) (fun x hx => ?_) fun y _ => ?_).symm
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have h := (hc y).1
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact ⟨fun e => h.2 (congrArg Subtype.val e), fun e => h.1 (congrArg Subtype.val e)⟩
  · exact Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff y).1 y.2).1
      ((G.mem_points_iff z).1 z.2).1 (congrArg Subtype.val h))
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hx.2 hx.1
    exact ⟨y, Finset.mem_univ y, Subtype.ext hy⟩
  · exact congrArg w (G.label_collapse l μ y _ rfl).symm

/-- The scalar of the disjoint union of two surfaces: `2 ^ (u X * v Y)`. -/
def twistScalar (u v : Λ → ℤ) (X Y : Labeled Λ) : ℂˣ :=
  Units.mk0 (2 : ℂ) two_ne_zero ^ (charge u X * charge v Y)

variable [Finite Λ]

/-- **The modular functor with disjoint unions twisted by two odd charges**, on the same spaces,
morphisms and glueing isomorphisms. -/
def unionTwist {u v : Λ → ℤ} (hu : IsOdd u) (hv : IsOdd v) (V : BordismB.ModularFunctor Λ) :
    BordismB.ModularFunctor Λ where
  __ := V
  unionIso X Y := (V.unionIso X Y).trans (LinearEquiv.smulOfUnit (twistScalar u v X Y))
  unionIso_map {X X' Y Y'} f g h hh x := by
    show (twistScalar u v X' Y' : ℂ) • V.unionIso X' Y' (V.map h x) =
      TensorProduct.map _ _ ((twistScalar u v X Y : ℂ) • V.unionIso X Y x)
    rw [V.unionIso_map f g h hh, map_smul, twistScalar, twistScalar, charge_eq_of_hom u f,
      charge_eq_of_hom v g]
  unionIso_assoc X Y Z x := by
    have h : ∀ (A B : Labeled Λ),
        ((V.unionIso A B).trans (LinearEquiv.smulOfUnit (twistScalar u v A B))).toLinearMap =
          (twistScalar u v A B : ℂ) • (V.unionIso A B).toLinearMap := fun A B => rfl
    show TensorProduct.assoc ℂ _ _ _ (TensorProduct.map _ LinearMap.id
        ((twistScalar u v (X.sum Y) Z : ℂ) • V.unionIso (X.sum Y) Z x)) =
      TensorProduct.map LinearMap.id _
        ((twistScalar u v X (Y.sum Z) : ℂ) • V.unionIso X (Y.sum Z) (V.map _ x))
    rw [h, h, TensorProduct.map_smul_left, TensorProduct.map_smul_right]
    simp only [LinearMap.smul_apply, map_smul, smul_smul]
    rw [V.unionIso_assoc]
    congr 1
    simp only [twistScalar, charge_sum, ← Units.val_mul, ← zpow_add]
    ring_nf
  glueIso_sum_left {S S' T p q c c'} G G' l m ι hι hG x μ := by
    show (twistScalar u v _ _ : ℂ) • V.unionIso _ _ (V.map (ι μ) (V.glueIso G' _ x μ)) =
      TensorProduct.map _ LinearMap.id ((twistScalar u v _ _ : ℂ) • V.unionIso _ _ x)
    rw [V.glueIso_sum_left G G' l m ι hι hG, map_smul, twistScalar, twistScalar,
      charge_glue hu]
  glueIso_sum_right {S S' T p q c c'} G G' l m ι hι hG x μ := by
    show (twistScalar u v _ _ : ℂ) • V.unionIso _ _ (V.map (ι μ) (V.glueIso G' _ x μ)) =
      TensorProduct.map LinearMap.id _ ((twistScalar u v _ _ : ℂ) • V.unionIso _ _ x)
    rw [V.glueIso_sum_right G G' l m ι hι hG, map_smul, twistScalar, twistScalar,
      charge_glue hv]

/-- **The twisted functor has no symmetric unions** when the functor has them and the two orders
of two surfaces with spaces other than zero get different scalars. -/
theorem not_hasSymmetricUnion_unionTwist {u v : Λ → ℤ} (hu : IsOdd u) (hv : IsOdd v)
    {V : BordismB.ModularFunctor Λ} (hV : HasSymmetricUnion V) {X Y : Labeled Λ}
    (hne : charge u X * charge v Y ≠ charge u Y * charge v X)
    [Nontrivial (V.obj X)] [Nontrivial (V.obj Y)] :
    ¬ HasSymmetricUnion (unionTwist hu hv V) := by
  intro H
  obtain ⟨σ, φ, hσ, h₁, h₂⟩ := Comparison.exists_exchangeHom X Y
  have : Nontrivial (V.obj X ⊗[ℂ] V.obj Y) :=
    (Module.nontrivial_of_finrank_pos (R := ℂ) (by
      rw [Module.finrank_tensorProduct]
      exact Nat.mul_pos Module.finrank_pos Module.finrank_pos))
  obtain ⟨t, ht⟩ := exists_ne (0 : V.obj X ⊗[ℂ] V.obj Y)
  obtain ⟨z, rfl⟩ := (V.unionIso X Y).surjective t
  have e : (twistScalar u v Y X : ℂ) • V.unionIso Y X (V.map σ z) =
      TensorProduct.comm ℂ (V.obj X) (V.obj Y) ((twistScalar u v X Y : ℂ) • V.unionIso X Y z) :=
    H X Y σ φ hσ h₁ h₂ z
  rw [map_smul, hV X Y σ φ hσ h₁ h₂ z] at e
  have h := smul_left_injective ℂ (by simpa using ht) e
  have h2 := congrArg (fun r : ℂ => Real.log ‖r‖) h
  simp only [twistScalar, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
    Complex.norm_ofNat, Real.log_zpow, mul_eq_mul_right_iff] at h2
  rcases h2 with h2 | h2
  · exact hne (Int.cast_injective h2).symm
  · exact (Real.log_pos one_lt_two).ne' h2

end General

section SlThree

/-- The charge which is `1` at `(1, 0)` and `-1` at `(0, 1)`. -/
def fundamentalCharge (a : LevelLabel (N := 1 + 2) (by norm_num) 2) : ℤ :=
  (if a.weight.1 = ![1, 0] then 1 else 0) - if a.weight.1 = ![0, 1] then 1 else 0

/-- The charge which is `1` at `(2, 0)` and `-1` at `(0, 2)`. -/
def currentCharge (a : LevelLabel (N := 1 + 2) (by norm_num) 2) : ℤ :=
  (if a.weight.1 = ![2, 0] then 1 else 0) - if a.weight.1 = ![0, 2] then 1 else 0

/-- The dual weight exchanges the two coordinates. -/
theorem dual_weight_eq_iff (a : LevelLabel (N := 1 + 2) (by norm_num) 2) (i j : ℤ) :
    (LabelSet.dual a).weight.1 = ![i, j] ↔ a.weight.1 = ![j, i] := by
  constructor <;> intro h <;> funext k
  · have h0 : a.weight.1 (1 : Fin 2) = i := congrFun h (0 : Fin 2)
    have h1 : a.weight.1 (0 : Fin 2) = j := congrFun h (1 : Fin 2)
    fin_cases k
    exacts [h1, h0]
  · fin_cases k
    exacts [congrFun h (1 : Fin 2), congrFun h (0 : Fin 2)]

/-- The first charge is odd. -/
theorem isOdd_fundamentalCharge : IsOdd fundamentalCharge := fun a => by
  simp only [fundamentalCharge, dual_weight_eq_iff]
  ring

/-- The second charge is odd. -/
theorem isOdd_currentCharge : IsOdd currentCharge := fun a => by
  simp only [currentCharge, dual_weight_eq_iff]
  ring

/-- A label from its two coordinates. -/
def label (i j : ℕ) (h : i + j ≤ 2) : LevelLabel (N := 1 + 2) (by norm_num) 2 :=
  ⟨![(i : ℤ), j], (QuantumGroup.CartanDatum.mem_levelWeights_typeA_iff (by norm_num)).2
    ⟨fun k => by fin_cases k <;> simp, by
      show ∑ k : Fin 2, ![(i : ℤ), (j : ℤ)] k ≤ 2
      simp [Fin.sum_univ_two]
      omega⟩⟩

/-- The sphere with three standard points labelled `(1, 0)`, `b`, `(1, 0)`. -/
abbrev boxSphere (b : LevelLabel (N := 1 + 2) (by norm_num) 2) :
    Labeled (LevelLabel (N := 1 + 2) (by norm_num) 2) :=
  standardLabeled ![label 1 0 (by norm_num), b, label 1 0 (by norm_num)]

/-- The charge of a labelled standard sphere. -/
theorem charge_standardLabeled {Λ : Type} {n : ℕ} (w : Λ → ℤ) (l : Fin n → Λ) :
    charge w (standardLabeled l) = ∑ j, w (l j) :=
  (Fintype.sum_bijective (standardNumbering n) (standardNumbering n).bijective (fun j => w (l j))
    (fun p => w ((standardLabeled l).label p))
    fun j => congrArg w (standardLabeled_label l j).symm).symm

variable {V : BordismB.ModularFunctor (LevelLabel (N := 1 + 2) (by norm_num) 2)}
  {e : SectionIdentification V}

include e in
/-- The two box spheres of the example have lines. -/
theorem nontrivial_boxSphere (b : LevelLabel (N := 1 + 2) (by norm_num) 2)
    (hb : ∃ k, dualWeight b.weight.1 =
      (label 1 0 (by norm_num)).weight.1 + boxShift (1 + 2) k) :
    Nontrivial (V.obj (boxSphere b)) := by
  classical
  obtain ⟨m, ⟨c⟩⟩ := exists_pointedCurve (boxSphere b).toMarkedSurface
  let P := standardNumbering 3
  have hlab : ∀ j, (boxSphere b).label (P j) =
      ![label 1 0 (by norm_num), b, label 1 0 (by norm_num)] j := standardLabeled_label _
  have hz : ((boxSphere b).label (P 2)).weight.1 = boxShift (1 + 2) 0 := by
    rw [hlab]
    funext k
    fin_cases k <;> simp [label, LevelLabel.weight, boxShift]
  refine Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0) ?_
  rw [(e (boxSphere b)).finrank_eq]
  refine (finrank_flatSections _ _ c).trans ?_
  refine (finrank_vacua_markedSphere_box _ (boxSphere b).label (P 0) (P 1) (P 2)
    (P.injective.ne (by decide)) (P.injective.ne (by decide)) (P.injective.ne (by decide))
    (fun w => ?_) hz c).trans (if_pos ?_)
  · obtain ⟨j, rfl⟩ := P.surjective w
    fin_cases j
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rw [hlab, hlab]
    exact hb

/-- **Morphisms and sewing alone leave unions free**: for `sl(3)` at level two some modular
functor has an identification of its spaces under which morphisms act as on the vacua and glueing
is sewing, and no symmetric disjoint unions. -/
theorem exists_not_hasSymmetricUnion :
    ∃ (W : BordismB.ModularFunctor (LevelLabel (N := 1 + 2) (by norm_num) 2))
      (e : SectionIdentification W),
      (∀ (X Y : Labeled (LevelLabel (N := 1 + 2) (by norm_num) 2)) (f : X ⟶ Y) (x : W.obj X),
        IsSectionImage f (e X x) (e Y (W.map f x))) ∧
      IsSewing W e ∧ ¬ HasSymmetricUnion W := by
  obtain ⟨V, e, he⟩ := exists_isVacuaIdentification_level (N := 1 + 2) (by norm_num) 2
  by_cases hV : HasSymmetricUnion V
  swap
  · exact ⟨V, e, he.1, he.2.2, hV⟩
  refine ⟨unionTwist isOdd_fundamentalCharge isOdd_currentCharge V, e, he.1, he.2.2, ?_⟩
  have := nontrivial_boxSphere (e := e) (label 1 0 (by norm_num)) ⟨1, by
    funext k
    fin_cases k <;> simp [label, LevelLabel.weight, boxShift, dualWeight]⟩
  have := nontrivial_boxSphere (e := e) (label 0 2 (by norm_num)) ⟨0, by
    funext k
    fin_cases k <;> simp [label, LevelLabel.weight, boxShift, dualWeight]⟩
  refine not_hasSymmetricUnion_unionTwist _ _ hV (X := boxSphere (label 1 0 (Nat.le_succ 1)))
    (Y := boxSphere (label 0 2 le_rfl)) ?_
  simp only [charge_standardLabeled, Fin.sum_univ_three]
  simp [fundamentalCharge, currentCharge, label, LevelLabel.weight]

end SlThree

end FarTopology.ConformalBlocks.UnionTwist

end
