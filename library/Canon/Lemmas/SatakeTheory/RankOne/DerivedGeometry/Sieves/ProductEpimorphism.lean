import Canon.Lemmas.DerivedGeometry.PiZeroZero
import Canon.Lemmas.DerivedGeometry.Sieves.InitialTransfer
import Canon.Lemmas.DerivedGeometry.SmoothDescent.IdempotentDecomposition
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.FlatDescent.AnimatedProducts

/-!
# The legs of a finite product of animated algebras

When semifree algebras model animated algebras, the leg of a finite product is strongly initial
among the arrows that receive a map from it, being a localisation at an idempotent, and an arrow
receiving maps from two different legs ends at a final algebra, its components being the zero
ring.

## Main results

* `DerivedGeometry.isEpiArrow_productLeg`.
* `DerivedGeometry.isStronglyFinal_of_edges_productLegs`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory
open InfinityCat.LeftLocalization hiding edgeClass
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.LeftLocalization

/-- An arrow out of a point mapped to another over an invertible edge is an epimorphism with it. -/
theorem IsEpiArrow.of_comp {S : SSet.{u}} [SSet.Quasicategory S] {s : S _⦋0⦌}
    {v c : (LeftLocalization.slice s) _⦋0⦌} (q : SSet.Edge ((sliceEnd s).app _ v)
      ((sliceEnd s).app _ c))
    (hq : InfinityCat.IsInvertibleEdge q) (h : LeftLocalization.edgeClass
      (LeftLocalization.sliceEdge v) ≫ LeftLocalization.edgeClass q =
      LeftLocalization.edgeClass (LeftLocalization.sliceEdge c))
    (hc : IsEpiArrow c) : IsEpiArrow v := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  obtain ⟨ε, hεq⟩ := exists_edge_of_compStruct t
  have := quasicategory_slice s
  have hε : InfinityCat.IsInvertibleEdge ε := (isInvertibleEdge_iff_edge _).2
    ((leftFibrations_sliceEnd s).isInvertibleEdge_of_map
      ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_of_edge_eq (f' := ε.map (sliceEnd s))
        hεq.symm hq)))
  obtain ⟨i, hi⟩ := TwoCells.exists_homMk_eq
    (@CategoryTheory.inv _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class ε).1 hε))
  exact hc.of_edge i ((isInvertibleEdge_iff_isIso_class i).2 (hi ▸ inferInstance))

end SatakeTheory.RankOne.InfinityCat.LeftLocalization

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A map whose two squares agree with the same model is the model's followed by the
comparisons. -/
private theorem comp_eq_of_squares {E : Type*} [Category E] {A A' B B' M : E} (c : A' ⟶ A)
    (e : A ⟶ B) (m : A' ⟶ M) (c' : A ⟶ A') (g : A ⟶ B') (C : M ≅ B) (D : B' ≅ M)
    (hc : IsIso c) (h : c ≫ e = m ≫ C.hom) {q : B ⟶ B'} (hc' : c' = @inv _ _ _ _ c hc)
    (h' : c' ≫ m = g ≫ D.hom) (hq : q = (C.symm.trans D.symm).hom) : e ≫ q = g := by
  subst hq
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, ← h',
    Iso.comp_inv_eq, Category.assoc, ← h, hc', IsIso.inv_hom_id_assoc]

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A map that is one of a family bijective on homology is an epimorphism.** -/
theorem isEpiArrow_of_bijective_homology {n : ℕ} {R : (semifreeAlgebras k).Obj}
    (T : Fin n → (semifreeAlgebras k).Obj) (η : ∀ i, R.1 ⟶ (T i).1)
    (hη : ∀ m : ℤ, Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (η i) m c)
    (i : Fin n) (c : (LeftLocalization.slice (algebraVertex R)) _⦋0⦌)
    (hc : (LeftLocalization.sliceEdge c).edge = (algebraEdge (η i)).edge) : IsEpiArrow c := by
  have := quasicategory_dgAlgebra k
  obtain ⟨r, hr, hπ⟩ := isStronglyInitial_idempotentLocus T η hη
  obtain ⟨hmem, hinit⟩ := hπ i
  have hPQ := altSliceOfSlice_mem_idempotentLocus_iff (R := R) (hr.idem i)
  have := isIso_altSliceOfSlice (algebraVertex R)
  have key : ∀ (y : (DGAlgebra k) _⦋0⦌) (e : SSet.Edge (algebraVertex R) y),
      (LeftLocalization.sliceEdge c).edge = e.edge →
      (altSliceOfSlice (algebraVertex R)).app _ c = altSlice.edgeVertex (algebraVertex R) e := by
    intro y e he
    obtain rfl : (sliceEnd (algebraVertex R)).app _ c = y :=
      (LeftLocalization.sliceEdge c).tgt_eq.symm.trans ((congrArg _ he).trans e.tgt_eq)
    rw [altSliceOfSlice_app, SSet.Edge.ext he]
  have he := key _ _ hc
  have hcP : c ∈ unitArrows (dgAlgebraPiZero k) ![r i] := (hPQ c).1 (he.symm ▸ hmem)
  refine IsEpiArrow.of_set _ (fun e => mem_unitArrows_of_edge _ e) hcP ?_
  refine (isStronglyInitial_preimage_iff (φ := altSliceOfSlice (algebraVertex R))
    (fun _ _ _ _ => HasLiftingProperty.of_right_iso _ _) hPQ hcP).1 ?_
  suffices ∀ y (hy : y ∈ (InfinityCat.fullSubcomplex _ (idempotentLocus R (r i))).obj (op ⦋0⦌)),
      y = altSlice.edgeVertex (algebraVertex R) (algebraEdge (η i)) →
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ (idempotentLocus R (r i)) :
        SSet.{u + 1})) ⟨y, hy⟩ from this _ _ he
  rintro _ _ rfl
  exact hinit

omit [Algebra ℚ k] in
/-- A map of animated algebras through which a class becomes both one and zero ends at an algebra
with zero components. -/
theorem subsingleton_of_one_and_zero {b x y z : (animatedAlgebras k) _⦋0⦌} (f : SSet.Edge b x)
    (g : SSet.Edge b y) (e : SSet.Edge x z) (e' : SSet.Edge y z) (h : SSet.Edge b z)
    (hs : Nonempty (SSet.Edge.CompStruct f e h)) (hs' : Nonempty (SSet.Edge.CompStruct g e' h))
    (a : (nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) b) : CommAlgCat.{u} k))
    (h₁ : (nerve.homEquiv (f.map (animatedAlgebras.piZero k))).hom a = 1)
    (h₀ : (nerve.homEquiv (g.map (animatedAlgebras.piZero k))).hom a = 0) :
    Subsingleton ((animatedAlgebras.piZeroChain z).obj (0 : Fin 1)) := by
  obtain ⟨s⟩ := hs
  obtain ⟨s'⟩ := hs'
  have c₁ := ConcreteCategory.congr_hom (nerve.homEquiv_comp (s.map (animatedAlgebras.piZero k))) a
  have c₀ := ConcreteCategory.congr_hom (nerve.homEquiv_comp (s'.map (animatedAlgebras.piZero k))) a
  rw [CommAlgCat.comp_apply, h₁, map_one] at c₁
  rw [CommAlgCat.comp_apply, h₀, map_zero] at c₀
  exact subsingleton_of_zero_eq_one (c₀.trans c₁.symm)

omit [Algebra ℚ k] in
/-- Classes read along edges depend only on the simplices of the edges. -/
private theorem exists_of_edge_eq {n : ℕ} {b' b : (animatedAlgebras k) _⦋0⦌}
    {x y : Fin n → (animatedAlgebras k) _⦋0⦌} (g : ∀ l, SSet.Edge b' (x l))
    (f : ∀ l, SSet.Edge b (y l)) (hb : b' = b) (h : ∀ l, (g l).edge = (f l).edge)
    (i : Fin n)
    (a : (nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) b') : CommAlgCat.{u} k))
    (h₁ : (nerve.homEquiv ((g i).map (animatedAlgebras.piZero k))).hom a = 1)
    (h₀ : ∀ j : Fin n, j ≠ i →
      (nerve.homEquiv ((g j).map (animatedAlgebras.piZero k))).hom a = 0) :
    ∃ a : (nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) b) : CommAlgCat.{u} k),
      (nerve.homEquiv ((f i).map (animatedAlgebras.piZero k))).hom a = 1 ∧
      ∀ j : Fin n, j ≠ i →
        (nerve.homEquiv ((f j).map (animatedAlgebras.piZero k))).hom a = 0 := by
  subst hb
  obtain rfl : x = y := funext fun l =>
    (g l).tgt_eq.symm.trans ((congrArg _ (h l)).trans (f l).tgt_eq)
  obtain rfl : g = f := funext fun l => Edge.ext (h l)
  exact ⟨a, h₁, h₀⟩

variable (hE : InfinityCat.IsEquivalence (toAnimated k)) {n : ℕ}
  {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F)
  {b : (animatedAlgebras k) _⦋0⦌}
  (hb : F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))) = b)
  (v : ULift.{u + 1} (Fin n) → (LeftLocalization.slice b) _⦋0⦌)
  (hv : ∀ i, (LeftLocalization.sliceEdge (v i)).edge = (productLeg F i).edge)

include hE hF hb hv

/-- The legs of a finite product are, up to invertible edges, the images of maps of semifree
algebras jointly bijective on homology under an equivalence. -/
theorem exists_model_productLegs :
    ∃ (J : DGAlgebra k ⟶ animatedAlgebras k) (R : (semifreeAlgebras k).Obj)
      (T : Fin n → (semifreeAlgebras k).Obj) (η : ∀ i, R.1 ⟶ (T i).1),
      InfinityCat.IsEquivalence J ∧
      (∀ m : ℤ, Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (η i) m c) ∧
      J.app _ (algebraVertex R) = b ∧
      ∀ i, ∃ (g : SSet.Edge b (J.app _ (algebraVertex (T i))))
        (q : SSet.Edge ((sliceEnd b).app _ (v ⟨i⟩)) (J.app _ (algebraVertex (T i)))),
        g.edge = J.app _ (algebraEdge (η i)).edge ∧ InfinityCat.IsInvertibleEdge q ∧
          edgeClass (LeftLocalization.sliceEdge (v ⟨i⟩)) ≫ edgeClass q = edgeClass g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨R, T, η, Y, hY₀, hYe, hη, K, hK₀, hK₁, hK⟩ := exists_product_of_animated hE hF
  have hc : ∀ z, InfinityCat.IsInvertibleEdge (MapEdge.component K hK₀ hK₁ z) := fun z =>
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hK z)
  let leg (i : Fin n) := nerve.edgeMk (Quiver.Hom.op ((productShapeCofan.{u} n).inj ⟨i⟩))
  suffices key : ∀ (a b' : (animatedAlgebras k) _⦋0⦌) (xT y : Fin n → (animatedAlgebras k) _⦋0⦌)
      (cR : SSet.Edge a b') (cT : ∀ i, SSet.Edge (xT i) (y i))
      (t : ∀ i, SSet.Edge a (xT i)) (g : ∀ i, SSet.Edge b' (y i)),
      InfinityCat.IsInvertibleEdge cR → (∀ i, InfinityCat.IsInvertibleEdge (cT i)) →
      a = (toAnimated k).app _ (algebraVertex R) →
      (∀ i, (t i).edge = (toAnimated k).app _ (algebraEdge (η i)).edge) →
      b' = b → (∀ i, (g i).edge = (LeftLocalization.sliceEdge (v ⟨i⟩)).edge) →
      (∀ i, edgeClass cR ≫ edgeClass (g i) = edgeClass (t i) ≫ edgeClass (cT i)) → _ from
    key _ _ _ _ (MapEdge.component K hK₀ hK₁ (productVertex n)) (fun i =>
      MapEdge.component K hK₀ hK₁ _)
      (fun i => (leg i).map (Y ≫ toAnimated k)) (fun i => productLeg F ⟨i⟩) (hc _) (fun i => hc _)
      ((congrArg ((toAnimated k).app _) hY₀)) (fun i => congrArg ((toAnimated k).app _) (hYe i))
      hb (fun i => (hv ⟨i⟩).symm)
      (fun i => homMk_component_square K hK₀ hK₁ (leg i))
  rintro a b' xT y cR cT t g hcR hcT rfl ht rfl hg hsq
  obtain rfl : xT = fun i => (toAnimated k).app _ (algebraVertex (T i)) := funext fun i =>
    (t i).tgt_eq.symm.trans ((congrArg _ (ht i)).trans
      ((SSet.δ_naturality_apply (toAnimated k) 0 _).symm.trans
        (congrArg ((toAnimated k).app _) (algebraEdge (η i)).tgt_eq)))
  obtain rfl : y = fun i => (sliceEnd b').app _ (v ⟨i⟩) := funext fun i =>
    (g i).tgt_eq.symm.trans ((congrArg _ (hg i)).trans (LeftLocalization.sliceEdge (v ⟨i⟩)).tgt_eq)
  obtain rfl : g = fun i => LeftLocalization.sliceEdge (v ⟨i⟩) := funext fun i => Edge.ext (hg i)
  obtain rfl : t = fun i => (algebraEdge (η i)).map (toAnimated k) := funext fun i =>
    Edge.ext (ht i)
  have := (isInvertibleEdge_iff_isIso_class cR).1 hcR
  obtain ⟨cR', hcR'⟩ := TwoCells.exists_homMk_eq (CategoryTheory.inv (edgeClass cR))
  have hchoice : ∀ u, ∃ (z : (animatedAlgebras k) _⦋0⦌)
      (ε : SSet.Edge z ((toAnimated k).app _ u)), InfinityCat.IsInvertibleEdge ε ∧
        (u = algebraVertex R → z = b' ∧ ε.edge = cR'.edge) := fun u => by
    by_cases hu : u = algebraVertex R
    · subst hu
      exact ⟨_, cR', (isInvertibleEdge_iff_isIso_class cR').2 (by rw [hcR']; infer_instance),
        fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨_, Edge.id _, isInvertibleEdge_id _, fun h => absurd h hu⟩
  choose z ε hε hεR using hchoice
  obtain ⟨H, hH₁, hH₀, hHc⟩ := exists_homotopy_of_components (toAnimated k) z ε hε
  have hJ : AreNaturallyEquivalent (ι₀ ≫ H) (toAnimated k) :=
    ⟨H, rfl, hH₁, fun u => isInvertibleEdge_of_edge_eq (f := ε u) (hHc u).symm (hε u)⟩
  obtain ⟨hzR, hεe⟩ := hεR _ rfl
  refine ⟨ι₀ ≫ H, R, T, η, hE.of_areNaturallyEquivalent hJ.symm, hη, (hH₀ _).trans hzR,
    fun i => ?_⟩
  have hd : InfinityCat.IsInvertibleEdge (MapEdge.component H rfl hH₁ (algebraVertex (T i))) :=
    isInvertibleEdge_of_edge_eq (f := ε _) (hHc _).symm (hε _)
  have hsqH := homMk_component_square H rfl hH₁ (algebraEdge (η i))
  suffices key : ∀ (a' y' : (animatedAlgebras k) _⦋0⦌) (g' : SSet.Edge a' y')
      (e₀ : SSet.Edge a' ((toAnimated k).app _ (algebraVertex R)))
      (d : SSet.Edge y' ((toAnimated k).app _ (algebraVertex (T i)))),
      InfinityCat.IsInvertibleEdge d → a' = b' → e₀.edge = cR'.edge →
      edgeClass e₀ ≫ edgeClass ((algebraEdge (η i)).map (toAnimated k)) =
        edgeClass g' ≫ edgeClass d →
      ∃ (g'' : SSet.Edge b' y') (q : SSet.Edge ((sliceEnd b').app _ (v ⟨i⟩)) y'),
        g''.edge = g'.edge ∧ InfinityCat.IsInvertibleEdge q ∧
          edgeClass (LeftLocalization.sliceEdge (v ⟨i⟩)) ≫ edgeClass q = edgeClass g'' from
    key _ _ _ (MapEdge.component H rfl hH₁ (algebraVertex R)) _ hd ((hH₀ _).trans hzR)
      ((hHc _).trans hεe) hsqH
  rintro a' y' g' e₀ d hd rfl he₀ hg'
  obtain rfl : e₀ = cR' := Edge.ext he₀
  let C : HomotopyCategory.mk (V := (truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
        ((toAnimated k).app _ (algebraVertex (T i))) ≅ _ :=
    @asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class (cT i)).1 (hcT i))
  let D : HomotopyCategory.mk (V := (truncation 2).obj (animatedAlgebras k : SSet.{u + 1})) y' ≅
    _ :=
    @asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class d).1 hd)
  obtain ⟨q, hq⟩ := TwoCells.exists_homMk_eq (C.symm.trans D.symm).hom
  refine ⟨g', q, rfl, (isInvertibleEdge_iff_isIso_class q).2 (hq ▸ Iso.isIso_hom _), ?_⟩
  exact comp_eq_of_squares _ _ _ _ _ C D ‹_› (hsq i) hcR' hg' hq

/-- **The legs of a finite product are epimorphisms.** -/
theorem isEpiArrow_productLeg (i : ULift.{u + 1} (Fin n)) : IsEpiArrow (v i) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨J, R, T, η, hJ, hη, rfl, hlegs⟩ := exists_model_productLegs hE hF hb v hv
  obtain ⟨g, q, hg, hq, hgq⟩ := hlegs i.down
  obtain ⟨c, hct, hce⟩ := exists_sliceEdge_eq (algebraEdge (η i.down))
  have hc := (isEpiArrow_of_bijective_homology T η hη i.down c hce).map_of_isEquivalence hJ
  have he : (LeftLocalization.sliceEdge ((sliceMap J (algebraVertex R)).app _ c)).edge = g.edge :=
    by
    rw [hg, ← map_sliceEdge_edge, SSet.Edge.map_edge, hce]
  suffices key : ∀ (y : (animatedAlgebras k) _⦋0⦌) (g : SSet.Edge _ y)
      (q : SSet.Edge ((sliceEnd (J.app _ (algebraVertex R))).app _ (v i)) y),
      (LeftLocalization.sliceEdge ((sliceMap J (algebraVertex R)).app _ c)).edge = g.edge →
      InfinityCat.IsInvertibleEdge q →
      edgeClass (LeftLocalization.sliceEdge (v i)) ≫ edgeClass q = edgeClass g →
        IsEpiArrow (v i) from
    key _ g q he hq hgq
  intro y g q he hq hgq
  obtain rfl : (sliceEnd _).app _ ((sliceMap J (algebraVertex R)).app _ c) = y :=
    (LeftLocalization.sliceEdge _).tgt_eq.symm.trans ((congrArg _ he).trans g.tgt_eq)
  obtain rfl := Edge.ext he
  exact InfinityCat.LeftLocalization.IsEpiArrow.of_comp q hq hgq hc

omit [Algebra ℚ k] hE in
/-- Some class of the vertex of a product is one at one leg and zero at the others. -/
theorem exists_piZero_single (i : ULift.{u + 1} (Fin n)) :
    ∃ a : (nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) b) : CommAlgCat.{u} k),
      (nerve.homEquiv ((LeftLocalization.sliceEdge (v i)).map (animatedAlgebras.piZero k))).hom a =
      1 ∧
      ∀ j, j ≠ i → (nerve.homEquiv
        ((LeftLocalization.sliceEdge (v j)).map (animatedAlgebras.piZero k))).hom a = 0 := by
  classical
  obtain ⟨i⟩ := i
  have hbij := animatedAlgebras.bijective_piZero_productLeg hF
  obtain ⟨a, ha⟩ := hbij.2 fun l => if l = i then 1 else 0
  obtain ⟨a', h₁, h₀⟩ := exists_of_edge_eq (fun l => productLeg F ⟨l⟩) (fun l =>
    LeftLocalization.sliceEdge (v ⟨l⟩))
    hb (fun l => (hv ⟨l⟩).symm) i a ((congrFun ha i).trans (if_pos rfl))
    fun j hj => (congrFun ha j).trans (if_neg hj)
  refine ⟨a', h₁, fun j hj => ?_⟩
  obtain ⟨j⟩ := j
  exact h₀ j fun h => hj (ULift.ext _ _ h)

omit [Algebra ℚ k] hE in
/-- **An arrow that receives maps from two different legs of a product ends at a final algebra.** -/
theorem isStronglyFinal_of_edges_productLegs {i j : ULift.{u + 1} (Fin n)} (hij : i ≠ j)
    {z : (LeftLocalization.slice b) _⦋0⦌} (hi : Nonempty (SSet.Edge (v i) z))
    (hj : Nonempty (SSet.Edge (v j) z)) : IsStronglyFinal ((sliceEnd b).app _ z) := by
  have := animatedAlgebras.quasicategory k
  refine isStronglyFinal_of_subsingleton_piZero ?_
  obtain ⟨a, ha₁, ha₀⟩ := exists_piZero_single hF hb v hv i
  obtain ⟨φ, hφ⟩ := (nonempty_edge_slice_iff _ _).1 hi
  obtain ⟨ψ, hψ⟩ := (nonempty_edge_slice_iff _ _).1 hj
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq ψ
  exact subsingleton_of_one_and_zero (LeftLocalization.sliceEdge (v i))
    (LeftLocalization.sliceEdge (v j)) e e' (LeftLocalization.sliceEdge z)
    ((TwoCells.nonempty_compStruct_iff _ e _).2 hφ)
    ((TwoCells.nonempty_compStruct_iff _ e' _).2 hψ) a ha₁ (ha₀ j hij.symm)

end SatakeTheory.RankOne.DerivedGeometry

end
