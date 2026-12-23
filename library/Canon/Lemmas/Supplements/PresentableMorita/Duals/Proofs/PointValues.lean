import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ForgetPoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.TriangleEdges

/-!
# The values of arrows and triangles of a Morita category

The points of an arrow of a Morita category are the points of its value, and so are those of a
triangle.  The points of the sides of a triangle are the transports of its own points.

## Main definitions and results

* `Supplements.PointValues π q w`: such values for a map `π` that forgets points.
* `Supplements.PointedMorita.nonempty_pointValues`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat
open SSet (ι₀ ι₁ Edge)

noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Supplements

/-- CoCartesian transformations can be restricted. -/
theorem isCoCartesianTransformation_restrict {K K' X S : SSet.{u}} {p : X ⟶ S} {f : S _⦋1⦌}
    {H : K ⊗ Δ[1] ⟶ X} (hH : IsCoCartesianTransformation p f H) (a : K' ⟶ K) :
    IsCoCartesianTransformation p f (a ▷ _ ≫ H) := by
  refine ⟨by rw [Category.assoc, hH.1, whiskerRight_snd_assoc], fun k => ?_⟩
  have h := hH.2 (a.app _ k)
  rwa [← SSet.const_comp, ← lift_whiskerRight_assoc] at h

/-- The short sides of a triangle. -/
def shortSide : Fin 2 → Fin 3 :=
  ![2, 0]

/-- Values of the simplices of `Φ` in a symmetric monoidal infinity-category `V`, and of those of
`Ψ` in a fibration `W` over it, so that the points of a simplex are the points of its value. -/
structure PointValues {Ψ Φ : SimplicialObject SSet.{u}} (π : Ψ ⟶ Φ) {V W : SSet.{u}}
    (q : V ⟶ NFin.{u}) (w : W ⟶ V) where
  /-- The value of a simplex. -/
  value (k : ℕ) : Φ _⦋k⦌ ⟶ V
  /-- The point of the value that a simplex with points gives. -/
  point (k : ℕ) : Ψ _⦋k⦌ ⟶ W
  /-- It is a point of the value. -/
  point_comp (k : ℕ) : point k ≫ w = π.app (op ⦋k⦌) ≫ value k
  /-- The points of simplices are the points of their values. -/
  exists_lift (k : ℕ) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (a : A ⟶ Ψ _⦋k⦌) (b : B ⟶ Φ _⦋k⦌)
    (x : B ⟶ W) : a ≫ π.app (op ⦋k⦌) = i ≫ b → x ≫ w = b ≫ value k → a ≫ point k = i ≫ x →
      ∃ l : B ⟶ Ψ _⦋k⦌, i ≫ l = a ∧ l ≫ π.app (op ⦋k⦌) = b ∧ l ≫ point k = x
  /-- CoCartesian maps have coCartesian values. -/
  isCoCartesianEdge_point (k : ℕ) (e : Ψ _⦋k⦌ _⦋1⦌) :
    IsCoCartesianEdge (π.app (op ⦋k⦌)) e → IsCoCartesianEdge w ((point k).app _ e)
  /-- The value of an arrow has one member, which maps of arrows keep. -/
  proj_value (e : Φ _⦋1⦌ _⦋1⦌) : q.app _ ((value 1).app _ e) = NFin.{u}.σ 0 (NFin.pt 1)
  /-- The value of a triangle is related to those of its sides. -/
  side (j : Fin 3) (t : Φ _⦋2⦌ _⦋0⦌) :
    Edge ((value 2).app _ t) ((value 1).app _ ((Φ.δ j).app _ t))
  /-- The points of the sides are transported from the triangle. -/
  exists_transport (j : Fin 3) (t : Φ _⦋2⦌ _⦋0⦌) :
    ∃ H : (fibre (π.app (op ⦋2⦌)) t : SSet.{u}) ⊗ Δ[1] ⟶ W,
      IsCoCartesianTransformation w (side j t).edge H ∧
        ι₀ ≫ H = (fibre (π.app (op ⦋2⦌)) t).ι ≫ point 2 ∧
          ι₁ ≫ H = (fibre (π.app (op ⦋2⦌)) t).ι ≫ Ψ.δ j ≫ point 1
  /-- The short sides belong to the two members of the value of a triangle. -/
  exists_perm (t : Φ _⦋2⦌ _⦋0⦌) : ∃ σ : Equiv.Perm (Fin 2), ∀ j,
    q.app _ (side (shortSide (σ j)) t).edge = (NFin.rho 2 j).edge ∧
      IsCoCartesianEdge q (side (shortSide (σ j)) t).edge
  /-- The long side multiplies the two members. -/
  proj_side_one (t : Φ _⦋2⦌ _⦋0⦌) : q.app _ (side 1 t).edge = (NFin.fold 2).edge

/-- Isomorphic maps have the same values. -/
def PointValues.ofIso {Ψ Φ Λ C : SimplicialObject SSet.{u}} (α : Ψ ≅ Λ) (β : Φ ≅ C) {π : Ψ ⟶ Φ}
    {φ : Λ ⟶ C} (hw : α.hom ≫ φ = π ≫ β.hom) (hφ : ∀ d, IsCoCartesianFibration (φ.app d))
    {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (P : PointValues φ q w) :
    PointValues π q w where
  value k := β.hom.app (op ⦋k⦌) ≫ P.value k
  point k := α.hom.app (op ⦋k⦌) ≫ P.point k
  point_comp k := by
    rw [Category.assoc, P.point_comp]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.value k) (NatTrans.congr_app hw (op ⦋k⦌))).trans (Category.assoc _ _ _))
  exists_lift k {A B} i _ a b x h₁ h₂ h₃ := by
    have sq := isPullback_app_of_iso α β hw (op ⦋k⦌)
    obtain ⟨l, hl, hlb, hlx⟩ := P.exists_lift k i (a ≫ α.hom.app (op ⦋k⦌))
      (b ≫ β.hom.app (op ⦋k⦌)) x (by rw [Category.assoc, sq.w, reassoc_of% h₁])
      (by rw [h₂, Category.assoc]) (by rw [Category.assoc, h₃])
    refine ⟨sq.lift l b hlb, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _, ?_⟩
    · rw [Category.assoc, sq.lift_fst, hl]
    · rw [Category.assoc, sq.lift_snd, h₁]
    · rw [← Category.assoc, sq.lift_fst, hlx]
  isCoCartesianEdge_point k e he := P.isCoCartesianEdge_point k _
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback (hφ _)
      (isPullback_app_of_iso α β hw (op ⦋k⦌)) e).2 he)
  proj_value M := P.proj_value _
  side j t := (P.side j ((β.hom.app (op ⦋2⦌)).app _ t)).ofEq rfl
    (congrArg ((P.value 1).app (op ⦋0⦌)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (β.hom.naturality (SimplexCategory.δ j).op) (op ⦋0⦌)) t).symm)
  exists_transport j t := by
    obtain ⟨H, hH, h₀, h₁⟩ := P.exists_transport j ((β.hom.app (op ⦋2⦌)).app _ t)
    let a := fibreMapOver (β.hom.app (op ⦋2⦌)) (α.hom.app (op ⦋2⦌))
      (NatTrans.congr_app hw (op ⦋2⦌)) t
    have ha : a ≫ (fibre _ _).ι = (fibre (π.app (op ⦋2⦌)) t).ι ≫ α.hom.app (op ⦋2⦌) :=
      SSet.Subcomplex.lift_ι _ _
    refine ⟨a ▷ _ ≫ H, isCoCartesianTransformation_restrict hH a, ?_, ?_⟩
    · rw [SSet.ι₀_comp_assoc, h₀, reassoc_of% ha]
    · rw [SSet.ι₁_comp_assoc, h₁, reassoc_of% ha]
      exact congrArg ((fibre (π.app (op ⦋2⦌)) t).ι ≫ ·) (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ P.point 1) (α.hom.naturality (SimplexCategory.δ j).op).symm)).trans
          (Category.assoc _ _ _))
  exists_perm t := P.exists_perm _
  proj_side_one t := P.proj_side_one _

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ}

/-- The short sides are the parts of a triangle. -/
theorem δ_shortSide_edge (t : (composite q (1 : ℕ) ((lastShape n).obj ⦋2⦌)) _⦋0⦌) (i : Fin 2) :
    (structureEdge ((lastShape n).map (SimplexCategory.δ (shortSide i))) t).edge =
      (structureEdge ((lastShape n).map (intervalPart 1 1 i)) t).edge := by
  fin_cases i
  · refine congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ => (structureEdge ((lastShape n).map f) t).edge) ?_
    ext x : 3
    fin_cases x <;> rfl
  · refine congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ => (structureEdge ((lastShape n).map f) t).edge) ?_
    ext x : 3
    fin_cases x <;> rfl

/-- The values of algebras lie over the numbers of their cells. -/
theorem proj_pointAt_identityPlace {k : SegalGamma} {I : Fin n → SimplexCategory}
    (e : (composite q k I) _⦋1⦌) : q.app _ ((pointAt (identityPlace k I)).app _ e) =
      NFin.{u}.σ 0 (NFin.pt ((FinPtd.ofGamma.{u}.obj k).card * DeltaN.numCells I)) := by
  let K : SSet.{u} := gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I
  have h₁ : (pointAt (identityPlace k I) : composite q k I ⟶ V).app _ e =
      (algFamily (𝟙 (composite q k I))).app (op ⦋1⦌) (K.σ 0 (identityPlace k I), e) :=
    congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (algFamily (𝟙 (composite q k I))).app (op ⦋1⦌)
      (K.map r.op (identityPlace k I), e)) (Subsingleton.elim _ _)
  rw [h₁]
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) (K.σ 0 (identityPlace k I), e))
    (algFamily_comp_base (𝟙 (composite q k I)))).trans ?_
  refine (SSet.σ_naturality_apply (deltaPowerBase k (NDelta.overProj.{u} I)) 0 _).trans
    (congrArg (NFin.{u}.σ 0) ?_)
  exact (congrArg ((deltaPowerBase k (NDelta.overProj.{u} I)).app (op ⦋0⦌))
    (partStar_centre (fun _ : Fin 1 => 𝟙 k) fun _ => 𝟙 I)).symm.trans
      (partStar_comp_centre (fun _ : Fin 1 => 𝟙 k) fun _ => 𝟙 I)

/-- The value of a restricted algebra is a value of the algebra. -/
theorem IsMonoidalFibration.pointAt_restrComposite (h : IsMonoidalFibration q w) (hn : 1 ≤ n)
    {k : SegalGamma} {I I' : Fin n → SimplexCategory} (g : I' ⟶ I) (t : (composite q k I) _⦋0⦌) :
    (pointAt (place (𝟙 k) g) : composite q k I ⟶ V).app _ t =
      (pointAt (identityPlace k I') : composite q k I' ⟶ V).app _
        ((h.restrComposite hn k g).app _ t) := by
  have e := restrAlg_comp_pointAt ((exists_predStable_deltaPower h.base hn h.good).1 k) g
  exact congrArg (fun φ : composite q k I ⟶ V => φ.app (op ⦋0⦌) t) e.symm

/-- The values of the algebras of the shapes `([1], …, [1], [k])`. -/
def IsMonoidalFibration.pointValues (h : IsMonoidalFibration q w) (hn : 1 ≤ n) :
    PointValues (Functor.whiskerLeft (lastShape n).op (h.forgetFamily hn (1 : ℕ))) q w where
  value k := pointAt (identityPlace (1 : ℕ) ((lastShape n).obj ⦋k⦌))
  point k := pointAt (identityPlace (1 : ℕ) ((lastShape n).obj ⦋k⦌))
  point_comp k := (h.forgetAlg_comp_pointAt _ _ _).symm
  exists_lift k {A B} i _ a b x h₁ h₂ h₃ :=
    h.exists_lift_forgetAlg _ _ (isStronglyInitial_identityPlace _ _) i a b x h₁ h₂ h₃
  isCoCartesianEdge_point k e he := h.isCoCartesianEdge_forgetAlg_iff.1 he _
  proj_value e := (proj_pointAt_identityPlace e).trans (congrArg (fun k => NFin.{u}.σ 0 (NFin.pt k))
    ((one_mul _).trans (numCells_lastShape hn 1)))
  side j t := (structureEdge ((lastShape n).map (SimplexCategory.δ j)) t).ofEq rfl
    (h.pointAt_restrComposite hn ((lastShape n).map (SimplexCategory.δ j)) t)
  exists_transport j t := by
    obtain ⟨H, hH, h₀, h₁⟩ := h.exists_isCoCartesianTransformation_restrAlg
      ((lastShape n).map (SimplexCategory.δ j)) t
    refine ⟨H, hH, h₀, h₁.trans ?_⟩
    exact congrArg ((fibre _ t).ι ≫ ·) (restrAlg_comp_pointAt (h.predStable_isLifted hn (1 : ℕ))
      ((lastShape n).map (SimplexCategory.δ j))).symm
  exists_perm t := by
    obtain ⟨σ, hσ⟩ := exists_perm_structureEdge hn t h.base.isCoCartesianFibration
    refine ⟨σ, fun j => ?_⟩
    have e := δ_shortSide_edge t (σ j)
    exact ⟨(congrArg (q.app _) e).trans (hσ j).1, (congrArg (IsCoCartesianEdge q) e).mpr (hσ j).2⟩
  proj_side_one t := proj_structureEdge_long hn t

/-- **The points of a Morita category have values.** -/
theorem PointedMorita.nonempty_pointValues (P : PointedMorita q w n) (h : IsPointing q w)
    (hn : 1 ≤ n) : Nonempty (PointValues P.forgetLast q w) := by
  obtain ⟨α, β, hαβ⟩ := P.exists_family_iso h hn (1 : ℕ)
  exact ⟨.ofIso α β hαβ (fun _ => h.isMonoidalFibration.isCoCartesianFibration_forgetAlg _ _)
    (h.isMonoidalFibration.pointValues hn)⟩

end Supplements

end
