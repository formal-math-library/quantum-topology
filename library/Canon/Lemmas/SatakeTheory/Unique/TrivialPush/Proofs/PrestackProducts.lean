import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.SatakeTheory.Existence.Middle.FibreProductCube
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ProductEquivalences

/-!
# Maps to products of prestacks

Maps to a product, to a finite power or to a fibre product are given by their components, and
homotopies too.  If a prestack is the product of `W` with `D` by a map `v` to `W`, then a
contractible space over `W` pulls back along `v` to `D`.

## Main definitions and results

* `SatakeTheory.toPrestackPower`: maps to a finite power.
* `SatakeTheory.areNaturallyEquivalentOver_power`: homotopies between them.
* `SatakeTheory.isPointwiseEquivalence_iff_of_equivalent`: homotopic maps are equivalences together.
* `SatakeTheory.isPointwiseEquivalence_of_isPullback`: contractible spaces over a factor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsSpectral
open Limits (Fan IsLimit pullback pullback.lift pullback.fst pullback.snd pullback.condition)

noncomputable section

namespace SatakeTheory

section

variable {k : Type u} [CommRing k] {Y Z : Prestack k}

/-- Maps of prestacks that are homotopic over the algebras are pointwise equivalences together. -/
theorem isPointwiseEquivalence_iff_of_equivalent {f g : Y ⟶ Z}
    (h : AreNaturallyEquivalentOver Z.proj (Hom.points f) (Hom.points g)) :
    IsPointwiseEquivalence f ↔ IsPointwiseEquivalence g := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  rw [Hom.points_proj] at hH
  refine forall_congr' fun A => ?_
  refine HigherCat.isWeakEquivalence_iff_of_homotopy
    (pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ H) (stdSimplex.isTerminalObj₀.from _) ?_) ?_ ?_
  · rw [Category.assoc, hH, whiskerRight_fst_assoc, pullback.condition, SSet.comp_const,
      SSet.comp_const, SSet.comp_const]
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, h₀]
    exact (SSet.pullbackFibreMap_fst _ _ _).symm
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, h₁]
    exact (SSet.pullbackFibreMap_fst _ _ _).symm

/-- Maps to a fibre product. -/
theorem exists_hom_of_isPullback {P A B C : Prestack k} {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C}
    {g : B ⟶ C}
    (sq : IsPullback (Hom.points a) (Hom.points b) (Hom.points f) (Hom.points g)) (x : Z ⟶ A)
    (y : Z ⟶ B) (w : x ≫ f = y ≫ g) : ∃ z : Z ⟶ P, z ≫ a = x ∧ z ≫ b = y := by
  have w' : Hom.points x ≫ Hom.points f = Hom.points y ≫ Hom.points g := congrArg Hom.points w
  refine ⟨ObjectProperty.homMk (Over.homMk (sq.lift _ _ w') ?_),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_fst _ _ _)),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_snd _ _ _))⟩
  change sq.lift _ _ w' ≫ P.proj = Z.proj
  rw [← Hom.points_proj a, sq.lift_fst_assoc, Hom.points_proj]

end

variable {k : Type u} [Field k] {Y B D E U V W : Prestack k}

section

variable {p : E ⟶ W} (hp : leftFibrations (Hom.points p))
include hp

/-- Maps homotopic to one that lifts along a left fibration lift. -/
theorem exists_lift_of_equivalent {z : Y ⟶ E} {g : Y ⟶ W}
    (h : AreNaturallyEquivalentOver W.proj (Hom.points (z ≫ p)) (Hom.points g)) :
    ∃ z' : Y ⟶ E, g = z' ≫ p := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  obtain ⟨L, hL, hL₀⟩ := hp.exists_homotopy_lift₀ H (Hom.points z) h₀.symm
  have hg : (ι₁ ≫ L) ≫ Hom.points p = Hom.points g := by rw [Category.assoc, hL, h₁]
  refine ⟨ObjectProperty.homMk (Over.homMk (ι₁ ≫ L) ?_),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hg.symm)⟩
  refine (congrArg ((ι₁ ≫ L) ≫ ·) (Hom.points_proj p)).symm.trans ?_
  rw [← Category.assoc, hg, Hom.points_proj]

/-- **A contractible space over a factor** of a product pulls back to the other factor. -/
theorem isPointwiseEquivalence_of_isPullback (hE : IsPointwiseEquivalence (toPoint E)) {v : V ⟶ W}
    {r : V ⟶ D} (h : IsPointwiseEquivalence (prod.lift v r)) {a : U ⟶ V} {e : U ⟶ E}
    (sq : IsPullback (Hom.points a) (Hom.points e) (Hom.points v) (Hom.points p)) :
    IsPointwiseEquivalence (a ≫ r) := by
  have w : a ≫ v = e ≫ p := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  have hb := isPullback_prodMap_fst p D
  have h' : IsPointwiseEquivalence (prod.lift e (a ≫ r)) := by
    refine isPointwiseEquivalence_baseChange h (a := a) (b := prod.map p (𝟙 D))
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hb.flip hp) ?_
    refine (IsPullback.of_right (h₁₂ := Hom.points (prod.fst E D))
      (h₂₂ := Hom.points (prod.fst W D)) ?_ ?_ hb.flip).flip
    · rw [show Hom.points (prod.lift e (a ≫ r)) ≫ Hom.points (prod.fst E D) = Hom.points e from
        congrArg (fun m : U ⟶ E => Hom.points m) (prod.lift_fst _ _),
        show Hom.points (prod.lift v r) ≫ Hom.points (prod.fst W D) = Hom.points v from
        congrArg (fun m : V ⟶ W => Hom.points m) (prod.lift_fst _ _)]
      exact sq.flip
    · have e' : prod.lift e (a ≫ r) ≫ prod.map p (𝟙 D) = a ≫ prod.lift v r := ?_
      · exact congrArg (fun m : U ⟶ Prestack.prod W D => Hom.points m) e'
      refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, Category.assoc,
          prod.lift_fst, w]
      · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, Category.assoc,
          prod.lift_snd]
  have : IsIso (prod.snd (point k) D) := ⟨prod.lift (toPoint D) (𝟙 D),
    prod.hom_ext (toPoint_ext _ _)
      (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]),
    prod.lift_snd _ _⟩
  have hs := h'.comp ((hE.prodMap D).comp (isPointwiseEquivalence_of_isIso (prod.snd (point k) D)))
  rwa [prod.map_snd, Category.comp_id, prod.lift_snd] at hs

end

/-- Maps to a product are homotopic if their first components are and the second ones agree. -/
theorem areNaturallyEquivalentOver_lift {f g : Y ⟶ B} (r : Y ⟶ D)
    (h : AreNaturallyEquivalentOver B.proj (Hom.points f) (Hom.points g)) :
    AreNaturallyEquivalentOver (Prestack.prod B D).proj (Hom.points (prod.lift f r))
      (Hom.points (prod.lift g r)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  rw [Hom.points_proj] at hH
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy (T := Y.obj) (Prestack.prod B D).property
    (pullback.lift H (fst _ _ ≫ Hom.points r) (by
      rw [hH, Category.assoc, Hom.points_proj])) ?_ ?_ ?_
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (h₀.trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((ι₀_fst_assoc _ _).trans (pullback.lift_snd _ _ _).symm))
  · refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (h₁.trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((ι₁_fst_assoc _ _).trans (pullback.lift_snd _ _ _).symm))
  · refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    rw [Category.assoc, Hom.points_proj]

/-! ### Finite powers -/

variable (W) in
/-- The points of a finite power have members. -/
@[reducible] def powerMember (n : ℕ) (i : Fin n) : prestackPower W n ⟶ W :=
  ObjectProperty.homMk (powerEval W n i)

/-- The map to a power with given members. -/
def toPrestackPower {n : ℕ} (u : Fin n → (V ⟶ W)) : V ⟶ prestackPower W n :=
  ObjectProperty.homMk (powerLift fun i => (u i).hom)

/-- Its members. -/
theorem toPrestackPower_powerMember {n : ℕ} (u : Fin n → (V ⟶ W)) (i : Fin n) :
    toPrestackPower u ≫ powerMember W n i = u i :=
  ObjectProperty.hom_ext _ (powerLift_powerEval _ i)

variable (W) in
/-- A finite power is a product. -/
def powerIsLimit (n : ℕ) : IsLimit (Fan.mk (prestackPower W n) (powerMember W n)) :=
  Fan.IsLimit.mk _ (fun s => toPrestackPower s.proj)
    (fun s => toPrestackPower_powerMember s.proj)
    fun s _ hm => ObjectProperty.hom_ext _ (powerEval_hom_ext fun i =>
      (congrArg (fun g : s.pt ⟶ W => g.hom) (hm i)).trans
        (congrArg (fun g : s.pt ⟶ W => g.hom) (toPrestackPower_powerMember s.proj i)).symm)

/-- Maps to a power are homotopic if their members are. -/
theorem areNaturallyEquivalentOver_power {n : ℕ} {f g : Y ⟶ prestackPower W n}
    (h : ∀ i, AreNaturallyEquivalentOver W.proj (Hom.points (f ≫ powerMember W n i))
      (Hom.points (g ≫ powerMember W n i))) :
    AreNaturallyEquivalentOver (prestackPower W n).proj (Hom.points f) (Hom.points g) := by
  have := animatedAlgebras.quasicategory k
  choose _ H h₀ h₁ hH _ using h
  let T : Over (animatedAlgebras k) := Over.mk (fst Y.points Δ[1] ≫ Y.proj)
  let K : T ⟶ (prestackPower W n).obj := powerLift fun i => Over.homMk (H i) (by
    rw [hH, Hom.points_proj]; rfl)
  have hK : ∀ i, K.left ≫ (powerEval W n i).left = H i := fun i =>
    congrArg (fun m : T ⟶ W.obj => m.left) (powerLift_powerEval _ i)
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy (T := Y.obj) (prestackPower W n).property
    K.left ?_ ?_ (Over.w K)
  · refine congrArg (fun m : Y.obj ⟶ (prestackPower W n).obj => m.left) (powerEval_hom_ext
      (a := (Over.homMk ι₀ (ι₀_fst_assoc _ _) : Y.obj ⟶ T) ≫ K) (b := f.hom) fun i => ?_)
    refine Over.OverMorphism.ext ?_
    exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (hK i)).trans (h₀ i))
  · refine congrArg (fun m : Y.obj ⟶ (prestackPower W n).obj => m.left) (powerEval_hom_ext
      (a := (Over.homMk ι₁ (ι₁_fst_assoc _ _) : Y.obj ⟶ T) ≫ K) (b := g.hom) fun i => ?_)
    refine Over.OverMorphism.ext ?_
    exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (hK i)).trans (h₁ i))

/-- A power with one more factor is a product. -/
theorem exists_isIso_option {P P' : Prestack k} {J : Type*} {q : Option J → (P ⟶ W)}
    (h : IsLimit (Fan.mk P q)) {q' : J → (P' ⟶ W)} (h' : IsLimit (Fan.mk P' q')) :
    ∃ e : P ⟶ P', (∀ j, e ≫ q' j = q (some j)) ∧ IsIso (prod.lift (q none) e) := by
  let e : P ⟶ P' := Fan.IsLimit.lift h' fun j => q (some j)
  let t : Prestack.prod W P' ⟶ P := Fan.IsLimit.lift h fun j =>
    j.elim (prod.fst W P') fun j => prod.snd W P' ≫ q' j
  have ht : ∀ j, t ≫ q j = j.elim (prod.fst W P') fun j => prod.snd W P' ≫ q' j :=
    Fan.IsLimit.fac h _
  have he : ∀ j, e ≫ q' j = q (some j) := Fan.IsLimit.fac h' _
  refine ⟨e, he, t, Fan.IsLimit.hom_ext h _ _ fun j => ?_,
    prod.hom_ext ?_ (Fan.IsLimit.hom_ext h' _ _ fun j => ?_)⟩
  · change (prod.lift (q none) e ≫ t) ≫ q j = 𝟙 P ≫ q j
    rw [Category.assoc, ht, Category.id_comp]
    exact match j with
      | none => prod.lift_fst _ _
      | some j => by
        change prod.lift (q none) e ≫ prod.snd W P' ≫ q' j = _
        rw [← Category.assoc, prod.lift_snd, he]
  · rw [Category.assoc, prod.lift_fst, ht, Category.id_comp]
    rfl
  · change ((t ≫ prod.lift (q none) e) ≫ prod.snd W P') ≫ q' j = (𝟙 _ ≫ prod.snd W P') ≫ q' j
    rw [Category.assoc t, prod.lift_snd, Category.assoc, he, ht, Category.id_comp]
    rfl

end SatakeTheory

end
