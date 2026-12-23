import Canon.NumberTheory.ModularForms.ModularCurve.Isogeny
import Mathlib.NumberTheory.HeckeRing.Defs

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix

noncomputable section

namespace ModularCurveIsogenySanity

universe u

namespace Scheme

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {E E' : EllipticCurve S}

private lemma isIso_left (φ : E ⟶ E') [IsIso φ] :
    IsIso ((CommGrp.forget _).map φ.hom).left := by
  have : IsIso φ.hom := inferInstanceAs (IsIso ((IsEllipticCurve S).ι.map φ))
  exact inferInstanceAs (IsIso ((Over.forget S).map ((CommGrp.forget _).map φ.hom)))

/-- An isomorphism of elliptic curves is an isogeny of degree `1`.
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem isIsogenyOfDegree_one_of_isIso (φ : E ⟶ E') [IsIso φ] :
    EllipticCurve.IsIsogenyOfDegree 1 φ := by
  have := isIso_left φ
  refine ⟨⟨inferInstance, ?_, inferInstance⟩, fun y => ?_⟩
  · infer_instance
  · rw [Scheme.Hom.finrank_eq_one_of_isIso]
    rfl

/-- Over a nonempty base an isomorphism of elliptic curves is not a `p`-isogeny for
`p ≠ 1`: its rank is `1`.
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem not_isIsogenyOfDegree_of_isIso [Nonempty S] (φ : E ⟶ E') [IsIso φ] {p : ℕ}
    (hp : p ≠ 1) : ¬ EllipticCurve.IsIsogenyOfDegree p φ := by
  rintro ⟨-, h⟩
  have := isIso_left φ
  obtain ⟨s⟩ := ‹Nonempty S›
  have hy := h ((η[E'.obj.X].left : S ⟶ E'.obj.X.left) s)
  rw [Scheme.Hom.finrank_eq_one_of_isIso] at hy
  exact hp hy.symm

/-- An isogeny of degree `1` is an isomorphism, and conversely (`Scheme.Hom.isIso_iff_finrank_eq`).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem isIsogenyOfDegree_one_iff_isIso (φ : E ⟶ E') :
    EllipticCurve.IsIsogenyOfDegree 1 φ ↔ IsIso φ := by
  refine ⟨fun ⟨⟨_, _, _⟩, h⟩ => ?_, fun _ => isIsogenyOfDegree_one_of_isIso φ⟩
  have : IsIso ((CommGrp.forget _).map φ.hom).left :=
    (Scheme.Hom.isIso_iff_finrank_eq _).2 (funext h)
  have : IsIso ((Over.forget S).map ((CommGrp.forget _).map φ.hom)) := this
  have hg : IsIso ((CommGrp.forget _).map φ.hom) := isIso_of_reflects_iso _ (Over.forget S)
  let e : E ≅ E' := (IsEllipticCurve S).isoMk (CommGrp.mkIso (@asIso _ _ _ _ _ hg)
    (IsMonHom.one_hom φ.hom.hom.hom.hom) (IsMonHom.mul_hom φ.hom.hom.hom.hom))
  exact (show e.hom = φ from rfl) ▸ inferInstance

/-- Degenerate case `n = 0`: over a nonempty base there is no level-`0` structure, since
`(a, b)` and `(-a, b)` in `ℤ² = (ℤ/0)²` give the same point `|a|P + |b|Q`.
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem isEmpty_levelCurve_zero [Nonempty S] : IsEmpty (LevelCurve 0 S) := by
  refine ⟨fun A => ?_⟩
  obtain ⟨s⟩ := ‹Nonempty S›
  let x : Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) _)) ≫ S.fromSpecResidueField s
  have hy : toUnit (Over.mk x) ≫ A.P ∈ torsionPoints A.E.obj 0 (Over.mk x) := by
    rw [torsionPoints, MonoidHom.mem_ker, powMonoidHom_apply, pow_zero]
  obtain ⟨ab, -, huniq⟩ := A.isLevelStructure.2.2 _ x _ hy
  have h1 := huniq (1, 0) (by simp)
  have h2 := huniq (-1, 0) (by simp)
  exact absurd (h1.trans h2.symm) (by decide)

variable {n p : ℕ}

/-- If the isogeny `φ` of a diagram is an isomorphism then `q₁` and `q₂` agree on it: `φ`
itself identifies `(E, α)` with `(E', α')`, by the compatibility `α' ∘ φ = α`.
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem sourceProj_eq_targetProj_of_isIso (D : HeckeDiagram n p S) [IsIso D.φ] :
    HeckeModuli.sourceProj (Quot.mk _ D) = HeckeModuli.targetProj (Quot.mk _ D) :=
  Quot.sound ⟨asIso D.φ, D.map_P, D.map_Q⟩

/-- `q₂` is the push-forward of the level structure along `φ`:
`q₂(E → E') = (E', φ(P), φ(Q))`.
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem targetProj_eq_pushforward (D : HeckeDiagram n p S) :
    HeckeModuli.targetProj (Quot.mk _ D) = Quot.mk _
      { E := D.target.E
        P := D.source.P ≫ (CommGrp.forget _).map D.φ.hom
        Q := D.source.Q ≫ (CommGrp.forget _).map D.φ.hom
        isLevelStructure := (congrArg₂ (IsLevelStructure D.target.E.obj n) D.map_P D.map_Q).mpr
          D.target.isLevelStructure } :=
  Quot.sound ⟨Iso.refl _,
    by simp only [Iso.refl_hom, ObjectProperty.FullSubcategory.id_hom]; exact D.map_P.symm,
    by simp only [Iso.refl_hom, ObjectProperty.FullSubcategory.id_hom]; exact D.map_Q.symm⟩

/-- `q₁` is natural: base change commutes with taking the source `(E, α)` of a diagram (3.14).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem sourceProj_map {T : Scheme.{u}} (f : T ⟶ S) (x : HeckeModuli n p S) :
    HeckeModuli.sourceProj (HeckeModuli.map f x) = LevelModuli.map f (HeckeModuli.sourceProj x) :=
  ConcreteCategory.congr_hom ((heckeModuliFunctor.sourceProj n p).naturality f.op) x

/-- `q₂` is natural: base change commutes with taking the target `(E', α')` of a diagram (3.14).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem targetProj_map {T : Scheme.{u}} (f : T ⟶ S) (x : HeckeModuli n p S) :
    HeckeModuli.targetProj (HeckeModuli.map f x) = LevelModuli.map f (HeckeModuli.targetProj x) :=
  ConcreteCategory.congr_hom ((heckeModuliFunctor.targetProj n p).naturality f.op) x

/-- The trivial group over the empty scheme is an elliptic curve (every condition is vacuous).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def emptyEllipticCurve : EllipticCurve (∅ : Scheme.{0}) :=
  ⟨CommGrp.trivial (Over (∅ : Scheme.{0})),
    ⟨inferInstanceAs (IsProper (𝟙 (∅ : Scheme.{0}))),
      ⟨fun x => isEmptyElim (show (∅ : Scheme.{0}) from x)⟩,
      ⟨fun _ _ y => isEmptyElim (y (default : Spec (.of _)))⟩⟩⟩

/-- Degenerate witness: over `S = ∅`, the trivial curve with `P = Q = 0` is a curve with a
level-`3` structure (every fibre condition is vacuous).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def levelCurveEmpty : LevelCurve 3 (∅ : Scheme.{0}) where
  E := emptyEllipticCurve
  P := 𝟙 _
  Q := 𝟙 _
  isLevelStructure := by
    refine ⟨MonoidHom.mem_ker.2 (toUnit_unique _ _), MonoidHom.mem_ker.2 (toUnit_unique _ _),
      fun K _ _ x => ?_⟩
    exact isEmptyElim (x (default : Spec (.of K)))

/-- Degenerate witness: over `S = ∅`, the identity of the trivial curve is a diagram (3.14)
of level `3` and degree `2` (the rank condition is vacuous: there are no points).
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
def heckeDiagramEmpty : HeckeDiagram 3 2 (∅ : Scheme.{0}) where
  source := levelCurveEmpty
  target := levelCurveEmpty
  φ := 𝟙 _
  isIsogenyOfDegree := ⟨(isIsogenyOfDegree_one_of_isIso (𝟙 levelCurveEmpty.E)).1,
    fun y => isEmptyElim (levelCurveEmpty.E.obj.X.hom.base y)⟩
  map_P := Category.comp_id _
  map_Q := Category.comp_id _

/-- Over `S = ∅` any two morphisms in `Over ∅` agree: every object lies over the empty scheme.
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem hom_ext_empty {X Y : Over (∅ : Scheme.{0})} (a b : X ⟶ Y) : a = b := by
  have : IsEmpty X.left := Function.isEmpty X.hom.base
  exact Over.OverMorphism.ext ((isInitialOfIsEmpty (X := X.left)).hom_ext _ _)

/-- `F_{3,2}(∅)` is nonempty: it contains the class of `heckeDiagramEmpty`.
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem nonempty_heckeModuli_empty : Nonempty (HeckeModuli 3 2 (∅ : Scheme.{0})) :=
  ⟨Quot.mk _ heckeDiagramEmpty⟩

/-- `M_n(∅)` has at most one element: any two curves over `∅` are isomorphic compatibly with
the level structures.
Catalogue: nt-def-the-functor-f-n-p-of-diagrams-of-p-isogenies-with-level-n-st. -/
theorem subsingleton_levelModuli_empty (n : ℕ) :
    Subsingleton (LevelModuli n (∅ : Scheme.{0})) := by
  refine ⟨fun x y => ?_⟩
  induction x using Quot.ind with | mk A => ?_
  induction y using Quot.ind with | mk B => ?_
  have : IsEmpty A.E.obj.X.left := Function.isEmpty A.E.obj.X.hom.base
  have : IsEmpty B.E.obj.X.left := Function.isEmpty B.E.obj.X.hom.base
  let a : A.E.obj.X ⟶ B.E.obj.X := Over.homMk ((isInitialOfIsEmpty (X := A.E.obj.X.left)).to _)
    ((isInitialOfIsEmpty (X := A.E.obj.X.left)).hom_ext _ _)
  let b : B.E.obj.X ⟶ A.E.obj.X := Over.homMk ((isInitialOfIsEmpty (X := B.E.obj.X.left)).to _)
    ((isInitialOfIsEmpty (X := B.E.obj.X.left)).hom_ext _ _)
  let e : A.E.obj.X ≅ B.E.obj.X := ⟨a, b, hom_ext_empty _ _, hom_ext_empty _ _⟩
  exact Quot.sound ⟨(IsEllipticCurve _).isoMk
    (CommGrp.mkIso e (hom_ext_empty _ _) (hom_ext_empty _ _)), hom_ext_empty _ _,
    hom_ext_empty _ _⟩

end Scheme

namespace GeneralLinearGroup

open Matrix.GeneralLinearGroup

variable (p : ℕ) [Fact p.Prime]

/-- Every `k ∈ GL₂(ℤ_p)` has `|det k|_p = 1`; so `GL₂(ℤ_p) ≠ GL₂(ℚ_p)`
(`diag(1, p)` is not in it).
Catalogue: nt-not-hecke-operator-t-p. -/
theorem norm_det_of_mem_padicIntSubgroup {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ padicIntSubgroup p) :
    ‖(k : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1 := by
  obtain ⟨k, rfl⟩ := hk
  have h : ((map PadicInt.Coe.ringHom k : GL (Fin 2) ℚ_[p]) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]).det =
      PadicInt.Coe.ringHom (k : Matrix (Fin 2) (Fin 2) ℤ_[p]).det :=
    (RingHom.map_det _ _).symm
  rw [h]
  exact PadicInt.isUnit_iff.mp ((Units.isUnit k).map Matrix.detMonoidHom)

private lemma norm_det_of_mem_doubleCoset {d x : GL (Fin 2) ℚ_[p]}
    (hx : x ∈ DoubleCoset.doubleCoset d (padicIntSubgroup p) (padicIntSubgroup p)) :
    ‖(x : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ =
      ‖(d : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul,
    norm_det_of_mem_padicIntSubgroup p ha, norm_det_of_mem_padicIntSubgroup p hb, _root_.one_mul,
    _root_.mul_one]

private lemma norm_det_padicDiagonal (i j : ℕ) :
    ‖((padicDiagonal p i j : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ =
      ‖(p : ℚ_[p])‖ ^ (i + j) := by
  simp [padicDiagonal, det_diagonal, Fin.prod_univ_two, pow_add]

/-- The swap `w = [[0, 1], [1, 0]] ∈ GL₂(ℤ_p)`. -/
private def swapZp : GL (Fin 2) ℤ_[p] :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩

/-- `T_p(diag(1, p)) = 1`.
Catalogue: nt-not-hecke-operator-t-p. -/
theorem heckeT_padicDiagonal_zero_one : heckeT p ℤ (padicDiagonal p 0 1) = 1 :=
  Set.indicator_of_mem (DoubleCoset.mem_doubleCoset_self _ _ _) _

/-- `T_p(diag(p, 1)) = 1`: `diag(p, 1) = w diag(1, p) w` with `w ∈ GL₂(ℤ_p)`, so `T_p` is
invariant on both sides (a one-sided coset `GL₂(ℤ_p) diag(1, p)` does not contain it).
Catalogue: nt-not-hecke-operator-t-p. -/
theorem heckeT_padicDiagonal_one_zero : heckeT p ℤ (padicDiagonal p 1 0) = 1 := by
  refine Set.indicator_of_mem (DoubleCoset.mem_doubleCoset.mpr
    ⟨map PadicInt.Coe.ringHom (swapZp p), MonoidHom.mem_range.mpr ⟨_, rfl⟩,
      map PadicInt.Coe.ringHom (swapZp p), MonoidHom.mem_range.mpr ⟨_, rfl⟩, ?_⟩) _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padicDiagonal, swapZp, diagonal_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.map_apply]

/-- `T_p(1) = 0`: `|det|_p = 1` on `1` but `|det|_p = p⁻¹` on the double coset of `diag(1, p)`.
Catalogue: nt-not-hecke-operator-t-p. -/
theorem heckeT_one : heckeT p ℤ 1 = 0 := by
  refine Set.indicator_of_notMem (fun h => ?_) _
  have h := norm_det_of_mem_doubleCoset p h
  rw [norm_det_padicDiagonal, Units.val_one, det_one, norm_one] at h
  rw [zero_add, pow_one] at h
  exact (Padic.norm_p_lt_one (p := p)).ne h.symm

/-- `R_p(diag(p, p)) = 1`.
Catalogue: nt-not-hecke-operator-t-p. -/
theorem heckeR_padicDiagonal_one_one : heckeR p ℤ (padicDiagonal p 1 1) = 1 :=
  Set.indicator_of_mem (DoubleCoset.mem_doubleCoset_self _ _ _) _

/-- `R_p(diag(1, p)) = 0`: `R_p` and `T_p` are different double cosets (`|det|_p = p⁻²`
against `p⁻¹`).
Catalogue: nt-not-hecke-operator-t-p. -/
theorem heckeR_padicDiagonal_zero_one : heckeR p ℤ (padicDiagonal p 0 1) = 0 := by
  refine Set.indicator_of_notMem (fun h => ?_) _
  have h := norm_det_of_mem_doubleCoset p h
  rw [norm_det_padicDiagonal, norm_det_padicDiagonal] at h
  have h0 : 0 < ‖(p : ℚ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h1 := Padic.norm_p_lt_one (p := p)
  have : ‖(p : ℚ_[p])‖ ^ (1 + 1) < ‖(p : ℚ_[p])‖ ^ (0 + 1) :=
    pow_lt_pow_right_of_lt_one₀ h0 h1 (by norm_num)
  exact this.ne h.symm

/-- Agreement with Mathlib's Hecke double cosets (`Mathlib.NumberTheory.HeckeRing.Defs`): `T_p`
is the indicator of the class of `diag(1, p)` in `HeckeCoset ⊤ GL₂(ℤ_p) GL₂(ℤ_p)`.
Catalogue: nt-not-hecke-operator-t-p. -/
theorem heckeT_ne_zero_iff_heckeCoset_mk (g : GL (Fin 2) ℚ_[p]) :
    heckeT p ℤ g ≠ 0 ↔
      HeckeCoset.mk (Δ := ⊤) (padicIntSubgroup p) (padicIntSubgroup p)
          ⟨g, Submonoid.mem_top g⟩ =
        HeckeCoset.mk (Δ := ⊤) (padicIntSubgroup p) (padicIntSubgroup p)
          ⟨padicDiagonal p 0 1, Submonoid.mem_top _⟩ := by
  rw [heckeT, Set.indicator_apply_ne_zero]
  refine ⟨fun h => Quotient.sound (DoubleCoset.doubleCoset_eq_of_mem h.1),
    fun h => ⟨?_, by simp⟩⟩
  have h' : DoubleCoset.doubleCoset g (padicIntSubgroup p : Set (GL (Fin 2) ℚ_[p]))
      (padicIntSubgroup p) = DoubleCoset.doubleCoset (padicDiagonal p 0 1) _ _ :=
    Quotient.exact h
  exact h' ▸ DoubleCoset.mem_doubleCoset_self _ _ _

end GeneralLinearGroup

end ModularCurveIsogenySanity
