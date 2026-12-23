import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.InfinityCat.LeftFibrationComponents
import Canon.Lemmas.InfinityCat.Operators.VerticalIso
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances

/-!
# Inverse images along homotopic maps

Two maps of prestacks over a base with homotopic maps of points have isomorphic inverse images, as
symmetric monoidal functors, and the isomorphism is the identity on sheaves from the base. When the
source has a strongly initial point and the points of the target are a left fibration over those of
the base, one edge in a fibre, between the two values at that point, is enough.

## Main results

* `SatakeTheory.MainEquivalence.exists_homotopy_of_edge`: homotopies over a base from one edge.
* `SatakeTheory.MainEquivalence.exists_colourFunctor_iso_of_homotopy`: homotopic symmetric monoidal
  functors on homotopy categories.
* `SatakeTheory.MainEquivalence.exists_pullback_iso_of_homotopy`: inverse images along homotopic maps.
* `SatakeTheory.MainEquivalence.exists_pullback_iso_of_edge`: inverse images along maps joined by an
  edge at a strongly initial point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne InfinityCat.Operators
  InfinityCat.HomotopyAction

namespace SatakeTheory.MainEquivalence

/-- Maps over the base of a left fibration are homotopic over it when an edge in a fibre joins
their values at a strongly initial vertex. -/
theorem exists_homotopy_of_edge {X T B : SSet.{u}} {q : X ⟶ T} (hq : SSet.leftFibrations q)
    {b : B _⦋0⦌} (hb : IsStronglyInitial b) {f g : B ⟶ X} (hfg : f ≫ q = g ≫ q)
    (e : SSet.Edge (f.app _ b) (g.app _ b)) (he : q.app _ e.edge = T.σ 0 (q.app _ (f.app _ b))) :
    ∃ H : B ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ H ≫ q = fst B _ ≫ f ≫ q := by
  let i : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  have hi : Mono i := (IsSplitMono.mk' ⟨stdSimplex.isTerminalObj₀.from B,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩).mono
  have hi' : leftAnodyne i := by
    have h : i = SSet.yonedaEquiv.symm b := (Equiv.eq_symm_apply _).2 (SSet.yonedaEquiv_const b)
    exact h ▸ hb.leftAnodyne
  let j := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let G : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ X := fst _ _ ≫ SSet.yonedaEquiv.symm e.edge
  have hG (v : Fin 2) (x : X _⦋0⦌) (hx : X.δ v.rev e.edge = x) :
      HigherCat.pathSpace.incl Δ[0] v ≫ G = SSet.const x := by
    subst hx
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e.edge, δ_yonedaEquiv_eq_app, Fin.rev_rev]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_fst _ _)).trans
      (SSet.const_comp _ _))
  obtain ⟨L, hL, -, hLv⟩ := hq.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι' _ hi') (fst B _ ≫ f ≫ q) ((β_ _ _).hom ≫ G)
    ((β_ B _).hom ≫ HigherCat.boundaryOneTensorDesc f g)
    (by
      have h : SSet.yonedaEquiv.symm e.edge ≫ q = SSet.const (q.app _ (f.app _ b)) := by
        rw [SSet.yonedaEquiv_symm_comp, he, Equiv.symm_apply_eq, SSet.yonedaEquiv_const_one]
      rw [Category.assoc, Category.assoc, h, SSet.comp_const, SSet.comp_const,
        whiskerRight_fst_assoc, SSet.const_comp, SSet.comp_const]
      rfl)
    (by
      rw [whiskerLeft_fst_assoc]
      ext n ⟨x, v⟩
      change q.app n (if stdSimplex.asOrderHom v.1 0 = 0 then f.app n x else g.app n x) =
        q.app n (f.app n x)
      split_ifs
      · rfl
      · exact (congrArg (fun φ : B ⟶ T => φ.app n x) hfg).symm)
    (by
      rw [BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right_assoc, HigherCat.boundary_ι_whiskerRight_comp,
        hG 0 _ e.src_eq, hG 1 _ e.tgt_eq, HigherCat.whiskerLeft_boundaryOneTensorDesc,
        SSet.const_comp, SSet.const_comp])
  obtain ⟨e₀, e₁⟩ := HigherCat.incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq
    (K := B) (L := (β_ Δ[1] B).hom ≫ L) (b₀ := f) (b₁ := g) (by
      rw [BraidedCategory.braiding_naturality_left_assoc, hLv, SymmetricCategory.symmetry_assoc])
  exact ⟨L, e₀, e₁, hL⟩

/-- A homotopy that is constant along a map has degenerate components at the values of that map. -/
theorem component_edge_of_whiskerRight {K L D : SSet.{u}} {f g : K ⟶ D} {Φ : K ⊗ Δ[1] ⟶ D}
    (h₀ : ι₀ ≫ Φ = f) (h₁ : ι₁ ≫ Φ = g) {q : L ⟶ K} {c : L ⟶ D}
    (hq : q ▷ Δ[1] ≫ Φ = fst _ _ ≫ c) (m : L _⦋0⦌) :
    (MapEdge.component Φ h₀ h₁ (q.app _ m)).edge = (SSet.Edge.id (f.app _ (q.app _ m))).edge := by
  have h : lift (SSet.const (q.app _ m)) (𝟙 Δ[1]) ≫ Φ =
      lift (SSet.const m) (𝟙 _) ≫ fst _ _ ≫ c := by
    rw [← hq, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  have hc : q ≫ f = c := by rw [← h₀, ← ι₀_comp_assoc, hq, ι₀_fst_assoc]
  refine (congrArg SSet.yonedaEquiv h).trans ((component_fst_comp _ m).trans ?_)
  rw [← hc]
  rfl

section

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f g : C.total ⟶ D.total}

/-- A homotopy of symmetric monoidal functors over the pointed finite sets, with invertible
components at the objects, is a monoidal isomorphism on homotopy categories, the identity at the
objects where its component is degenerate. -/
theorem exists_colourFunctor_iso_of_homotopy (hf : IsSymMonFunctor C.proj D.proj f)
    (hg : IsSymMonFunctor C.proj D.proj g) {Φ : C.total ⊗ Δ[1] ⟶ D.total} (h₀ : ι₀ ≫ Φ = f)
    (h₁ : ι₁ ≫ Φ = g) (hΦ : Φ ≫ D.proj = fst _ _ ≫ C.proj)
    (hi : ∀ x : (fibre C.proj (NFin.pt 1) : SSet.{u}) _⦋0⦌, IsInvertibleEdge
      (SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x.1) (𝟙 Δ[1]) ≫ Φ)))) :
    ∃ i : colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf) ≅ colourFunctor (isOperatorCategory_homotopyIndex C)
          (isOperatorCategory_homotopyIndex D) (ofSymMon hg), NatTrans.IsMonoidal i.hom ∧
      ∀ x hx, (MapEdge.component Φ h₀ h₁ x).edge = (SSet.Edge.id (f.app _ x)).edge →
        ∃ e, i.hom.app ⟨SSet.Truncated.HomotopyCategory.mk x, hx⟩ = eqToHom e := by
  have := quasicategory_total D
  let τ : (ofSymMon hf).functor ⟶ (ofSymMon hg).functor := homotopyNatTrans Φ h₀ h₁
  have hΦ' : Φ ≫ D.proj = fst _ _ ≫ f ≫ D.proj := hΦ.trans (congrArg (fst _ _ ≫ ·) hf.1.symm)
  have hτ (x) : ∃ h, (homotopyIndex D.proj).map (τ.app x) = eqToHom h := by
    obtain ⟨v, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective x
    exact ⟨_, (homotopyIndex_map_edgeClass D _).trans
      (arrowBelow_eq_eqToHom (app_component_edge h₀ h₁ hΦ' v)).choose_spec⟩
  let t := colourTrans (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D) τ
    fun x => (hτ x).choose_spec
  have ht (x) : IsIso (t.app x) := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨v, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective x
    exact @isIso_colourHom _ _ _ _ _ _ ((MapEdge.isInvertibleTransformation_iff_at Φ h₀ h₁ v).1
      (hi ⟨v, (mem_fibre_iff C v).2 hx⟩))
  have := NatIso.isIso_of_isIso_app t
  have ht' : NatTrans.IsMonoidal t := inferInstanceAs (NatTrans.IsMonoidal (colourTrans _ _ τ _))
  refine ⟨asIso t, ht', fun x hx hc => ?_⟩
  have hv : f.app _ x = g.app _ x := (SSet.Edge.id (f.app _ x)).tgt_eq.symm.trans
    ((congrArg _ hc.symm).trans (MapEdge.component Φ h₀ h₁ x).tgt_eq)
  have h := FreeSections.homMk_eq_eqToHom_of_degenerate hv (MapEdge.component Φ h₀ h₁ x) hc
  have e : (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
      (ofSymMon hf)).obj ⟨_, hx⟩ = (colourFunctor (isOperatorCategory_homotopyIndex C)
        (isOperatorCategory_homotopyIndex D) (ofSymMon hg)).obj ⟨_, hx⟩ :=
    Subtype.ext (congrArg (SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.total)) hv)
  exact ⟨e, Subtype.ext (h.trans (eqToHom_map Functor.Fiber.fiberInclusion e).symm)⟩

end

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y Z : Prestack k}

/-- The transformation of inverse images of a homotopy ends in inverse images along its ends. -/
theorem lift_const_pullbackHomotopyTensor (f : X ⟶ Y) (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) (v : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
    (hv : lift (𝟙 _) (SSet.const v) ≫ h = Hom.points f) :
    lift (𝟙 _) (SSet.const v) ≫ pullbackHomotopyTensor h hh = pullback f := by
  ext d s
  refine Subtype.ext (Prod.ext ?_ rfl)
  apply Functor.HomObj.ext
  funext m g
  ext x
  refine congrArg (s.1.1.app m (g ≫ 𝟙 m)) (?_ : _ = (dgPointsMap f).app m x)
  rw [← lift_id_const_dgPointsHomotopy f h hh v hv]
  rfl

/-- The transformation of inverse images of a homotopy over a base is constant on sheaves from the
base. -/
theorem pullback_pullbackHomotopyTensor (p : Y ⟶ Z) (f : X ⟶ Z) (h : X.points ⊗ Δ[1] ⟶ Y.points)
    (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) (e : h ≫ Hom.points p = fst _ _ ≫ Hom.points f) :
    (pullback p ▷ Δ[1]) ≫ pullbackHomotopyTensor h hh = fst _ _ ≫ pullback f := by
  ext d ⟨s, t⟩
  refine Subtype.ext (Prod.ext ?_ rfl)
  apply Functor.HomObj.ext
  funext m g
  ext x
  refine (congrArg (fun g => s.1.1.app m g _) (Category.comp_id (g ≫ 𝟙 m))).trans ?_
  refine congrArg (s.1.1.app m (g ≫ 𝟙 m)) ?_
  exact Subtype.ext (Prod.ext congr(($e).app m (x.1.1, Δ[1].map g t)) rfl)

end

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y Z O : Prestack k} {p : O ⟶ Y} {a b : Z ⟶ O}

/-- **Inverse images along homotopic maps** over a base are isomorphic, by the identity on sheaves
from the base. -/
theorem exists_pullback_iso_of_homotopy {H : Z.points ⊗ Δ[1] ⟶ O.points}
    (h₀ : ι₀ ≫ H = Hom.points a) (h₁ : ι₁ ≫ H = Hom.points b)
    (hH : H ≫ Hom.points p = fst _ _ ≫ Hom.points (a ≫ p)) :
    ∃ i : pullbackColourMap hm a ≅ pullbackColourMap hm b, NatTrans.IsMonoidal i.hom ∧
      ∀ M : ColoursQCoh hm Y, ∃ e, i.hom.app ((pullbackColourMap hm p).obj M) = eqToHom e := by
  have hH' : H ≫ O.proj = fst _ _ ≫ Z.proj := by
    rw [← Hom.points_proj p, ← Category.assoc, hH, Category.assoc, Hom.points_proj]
  have e₀ : ι₀ ≫ pullbackHomotopyTensor H hH' = pullback a :=
    lift_const_pullbackHomotopyTensor a H hH' _ h₀
  have e₁ : ι₁ ≫ pullbackHomotopyTensor H hH' = pullback b :=
    lift_const_pullbackHomotopyTensor b H hH' _ h₁
  obtain ⟨i, hi, hc⟩ := exists_colourFunctor_iso_of_homotopy (C := qcohMonoidal hm O)
    (D := qcohMonoidal hm Z) (isSymMonFunctor_pullback hm a) (isSymMonFunctor_pullback hm b) e₀ e₁
    (pullbackHomotopyTensor_proj H hH')
    fun x => (isInvertibleTransformation_pullbackHomotopy hm H hH' x).map (QCoh Z).ι
  refine ⟨i, hi, fun M => ?_⟩
  obtain ⟨x, hx⟩ := M
  obtain ⟨m, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective x
  exact hc _ _ (component_edge_of_whiskerRight e₀ e₁
    (pullback_pullbackHomotopyTensor p (a ≫ p) H hH' hH) m)

/-- **Inverse images along two maps over a base** are isomorphic, by the identity on sheaves from
the base, when the target is a left fibration over the base and an edge in a fibre joins the values
of the two maps at a strongly initial point. -/
theorem exists_pullback_iso_of_edge (hp : SSet.leftFibrations (Hom.points p))
    (h : a ≫ p = b ≫ p) {z : Z.points _⦋0⦌} (hz : IsStronglyInitial z)
    (ρ : SSet.Edge ((Hom.points a).app _ z) ((Hom.points b).app _ z))
    (hρ : (Hom.points p).app _ ρ.edge =
      Y.points.σ 0 ((Hom.points p).app _ ((Hom.points a).app _ z))) :
    ∃ i : pullbackColourMap hm a ≅ pullbackColourMap hm b, NatTrans.IsMonoidal i.hom ∧
      ∀ M : ColoursQCoh hm Y, ∃ e, i.hom.app ((pullbackColourMap hm p).obj M) = eqToHom e := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_edge hp hz (congrArg Hom.points h) ρ hρ
  exact exists_pullback_iso_of_homotopy hm h₀ h₁ hH

end SatakeTheory.MainEquivalence
