import Canon.Lemmas.DerivedGeometry.Sieves.InitialCone
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Sieves.ProductEpimorphism

/-!
# Finite products are detected by covering sieves

When semifree algebras model animated algebras, a left fibration over a lift of a finite product
diagram with contractible fibres over final algebras is local along that lift exactly when it
restricts by a trivial fibration to the sieve of the lifted legs.  So the covering sieves detect
finite products and derived stacks descend along them.

## Main results

* `DerivedGeometry.exists_sieve_product`.
* `DerivedGeometry.restricts_product_of_covers`: detection.
* `DerivedGeometry.PreservesFiniteProductsOfPoints.restricts_sieve`: descent.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory
open InfinityCat.LeftLocalization hiding edgeClass
open SatakeTheory.RankOne.InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.LeftLocalization

variable {S : SSet.{u}} [SSet.Quasicategory S] {a : S _⦋0⦌}

/-- The class of an arrow receiving a map from the identity is that of the map. -/
theorem edgeClass_of_edge_identityArrow {x : (LeftLocalization.slice a) _⦋0⦌}
    (e : SSet.Edge (identityArrow a) x) {c : S _⦋0⦌} (g : SSet.Edge a c)
    (hg : (e.map (sliceEnd a)).edge = g.edge) :
    ∃ q : SSet.Edge ((sliceEnd a).app _ x) c,
      InfinityCat.IsInvertibleEdge q ∧ LeftLocalization.edgeClass (LeftLocalization.sliceEdge x) ≫
        LeftLocalization.edgeClass q = LeftLocalization.edgeClass g := by
  obtain ⟨h₁⟩ := nonempty_compStruct_upper e
  obtain ⟨h₂⟩ := nonempty_compStruct_lower e
  have hcl := ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₁⟩).trans
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₂⟩).symm
  suffices key : ∀ (a' : S _⦋0⦌) (s₀ : SSet.Edge a a') (m : SSet.Edge a' ((sliceEnd a).app _ x)),
      a' = a → s₀.edge = S.σ 0 a → m.edge = g.edge →
      LeftLocalization.edgeClass s₀ ≫ LeftLocalization.edgeClass m =
        LeftLocalization.edgeClass (LeftLocalization.sliceEdge x) → _ from
    key _ _ _ (sliceEnd_identityArrow a) (InfinityCat.sliceEdge_identityArrow a) hg
      (hcl.trans ((congrArg (· ≫ _)
        (SSet.Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)))
  rintro a' s₀ m rfl hs₀ hm hm'
  obtain rfl : s₀ = SSet.Edge.id a' := SSet.Edge.ext hs₀
  obtain rfl : (sliceEnd a').app _ x = c :=
    m.tgt_eq.symm.trans ((congrArg _ hm).trans g.tgt_eq)
  obtain rfl : m = g := SSet.Edge.ext hm
  refine ⟨SSet.Edge.id _, isInvertibleEdge_id _, ?_⟩
  rw [← hm']
  exact (congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
    ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)))

/-- Contractible sections over the arrows out of a point give contractible fibres. -/
theorem exists_filling_of_restricts_bot {M : Over S} (hM : SSet.leftFibrations M.hom) (s : S _⦋0⦌)
    (h : Restricts (subι (sliceEnd s) (⊥ : (LeftLocalization.slice s).Subcomplex)) M) (n : ℕ)
    (u : (∂Δ[n] : SSet.{u}) ⟶ M.left) (hu : u ≫ M.hom = SSet.const s) :
    ∃ w : Δ[n] ⟶ M.left, ∂Δ[n].ι ≫ w = u ∧ w ≫ M.hom = SSet.const s := by
  let E := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  have : IsEmpty (E _⦋0⦌) := ⟨fun x => x.2⟩
  have : IsEmpty (((⊥ : (LeftLocalization.slice s).Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x => x.2⟩
  have : IsEmpty ((Over.mk ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫
    SSet.const s)).left _⦋0⦌) := ⟨fun x => x.2⟩
  let j : Over.mk ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ SSet.const s) ⟶
      Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) :=
    Over.homMk (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι rfl
  let i : Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ⟶ Over.mk (sliceEnd s) :=
    Over.homMk (SSet.yonedaEquiv.symm (identityArrow s)) (by
      dsimp
      rw [SSet.yonedaEquiv_symm_comp, sliceEnd_identityArrow, SSet.yonedaEquiv_symm_zero])
  obtain ⟨t⟩ := nonempty_hom_of_isEmpty (X := E)
    ((⊥ : (LeftLocalization.slice s).Subcomplex) : SSet.{u})
  let k : Over.mk ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ SSet.const s) ⟶
      sub (sliceEnd s) (⊥ : (LeftLocalization.slice s).Subcomplex) :=
    Over.homMk t (hom_ext_of_isEmpty_vertex _ _)
  have sq : j ≫ i = k ≫ subι (sliceEnd s) ⊥ := Over.OverMorphism.ext (hom_ext_of_isEmpty_vertex _ _)
  have hk : IsIso t := by
    obtain ⟨t'⟩ := nonempty_hom_of_isEmpty (X :=
      ((⊥ : (LeftLocalization.slice s).Subcomplex) : SSet.{u})) E
    exact ⟨t', hom_ext_of_isEmpty_vertex _ _, hom_ext_of_isEmpty_vertex _ _⟩
  have hk' : SSet.IsLocalAlong k M := SSet.isLocalAlong_of_leftAnodyne k
    (fun _ _ q hq => HasLiftingProperty.of_left_iso t q) hM
  have h' : SSet.IsLocalAlong (k ≫ subι (sliceEnd s) ⊥) M :=
    hk'.comp (SSet.isLocalAlong_of_restricts hM h)
  rw [← sq] at h'
  have hi : SSet.IsLocalAlong i M :=
    SSet.isLocalAlong_of_leftAnodyne i (isStronglyInitial_identityArrow s).leftAnodyne hM
  have : Mono j.left := inferInstanceAs (Mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
  obtain ⟨w, hw, hwu⟩ := SSet.IsLocalAlong.exists_extension_of_isEmpty hM
    (SSet.IsLocalAlong.of_comp_right hi h') (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
    (snd _ _ ≫ u) (by
      rw [Category.assoc, hu, SSet.comp_const]
      exact (SSet.comp_const _ _).symm)
  refine ⟨lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ w, ?_, ?_⟩
  · have := congrArg
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (∂Δ[n] : SSet.{u})) ≫ ·) hwu
    dsimp at this
    rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, lift_snd, Category.id_comp,
      Category.id_comp] at this
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    exact this
  · rw [Category.assoc, hw]
    dsimp

end SatakeTheory.RankOne.InfinityCat.LeftLocalization

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The base of a product cone. -/
abbrev productBase (n : ℕ) : SSet.{u + 1} :=
  nerve (Discrete (ULift.{u + 1} (Fin n)))ᵒᵖ

/-- The index of a vertex of the base of a product cone. -/
def baseIndex : (productBase.{u} n) _⦋0⦌ ≃ ULift.{u + 1} (Fin n) where
  toFun x := (x.obj 0).unop.as
  invFun i := nerveEquiv.symm (op (Discrete.mk i))
  left_inv _ := ComposableArrows.ext₀ rfl
  right_inv _ := rfl

instance : Finite ((productBase.{u} n) _⦋0⦌) := Finite.of_equiv _ baseIndex.symm

/-- The base of a product cone is discrete. -/
theorem isDiscrete_productBase : LeftLocalization.IsDiscrete (productBase.{u} n) := fun m z => by
  refine ⟨(productBase.{u} n).map (SimplexCategory.const ⦋0⦌ m 0).op z, ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp]
  refine CategoryTheory.Functor.ext (fun j => ?_) fun j j' g => Subsingleton.elim _ _
  exact (congrArg op (Discrete.ext (Discrete.eq_of_hom (z.map (homOfLE (Fin.zero_le j))).unop)))

variable [Algebra ℚ k] (hE : InfinityCat.IsEquivalence (toAnimated k))
  {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F)

include hE hF

/-- **Finite products are detected by the sieves of their legs.** -/
theorem exists_sieve_product {S : Over (animatedAlgebras k)} (hS : leftFibrations S.hom)
    (l : Over.mk F ⟶ S) :
    ∃ (s : S.left _⦋0⦌) (v : ULift.{u + 1} (Fin n) → (LeftLocalization.slice s) _⦋0⦌),
      S.hom.app _ s =
        F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))) ∧
      (∀ w : ULift.{u + 1} (Fin n) → (LeftLocalization.slice (S.hom.app _ s)) _⦋0⦌,
        (∀ i, (LeftLocalization.sliceEdge (w i)).edge = (productLeg F i).edge) → ∀ i,
          Nonempty (SSet.Edge (w i) ((sliceMap S.hom s).app _ (v i))) ∧
            Nonempty (SSet.Edge ((sliceMap S.hom s).app _ (v i)) (w i))) ∧
      ∀ M : Over S.left, leftFibrations M.hom →
        (∀ z : S.left _⦋0⦌, IsStronglyFinal (S.hom.app _ z) → ∀ (m : ℕ)
          (u : (∂Δ[m] : SSet.{u + 1}) ⟶ M.left), u ≫ M.hom = SSet.const z →
            ∃ w : Δ[m] ⟶ M.left, ∂Δ[m].ι ≫ w = u ∧ w ≫ M.hom = SSet.const z) →
        (Restricts (subι (sliceEnd s) (sieve v)) M ↔
          IsLocalAlong (Over.homMk (nerveMap WithTerminal.incl.op) rfl :
            Over.mk (nerveMap (WithTerminal.incl
              (C := Discrete (ULift.{u + 1} (Fin n)))).op ≫ l.left) ⟶ Over.mk l.left) M) := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  let star : (nerve (ProductShape.{u} n)ᵒᵖ : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))
  have hstar : IsStronglyInitial star := fun m σ hσ =>
    nerve_boundary_extension_of_isInitial (X := op (WithTerminal.star : ProductShape.{u} n))
      (initialOpOfTerminal WithTerminal.starTerminal) m σ hσ
  let s : S.left _⦋0⦌ := l.left.app _ star
  have hs : S.hom.app _ s = F.app _ star :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w l) (op ⦋0⦌)) star
  obtain ⟨φ, hφ, hφ₀⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (leftFibrations_sliceEnd s) l.left hstar (identityArrow s) (sliceEnd_identityArrow s)
  have := quasicategory_slice s
  have := quasicategory_slice (S.hom.app _ s)
  let r : productBase.{u} n ⟶ nerve (ProductShape.{u} n)ᵒᵖ :=
    nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op
  let v : ULift.{u + 1} (Fin n) → (LeftLocalization.slice s) _⦋0⦌ := fun i =>
    φ.app _ (r.app _ (baseIndex.symm i))
  -- the lifted legs have the classes of the legs
  have hclass : ∀ (w : ULift.{u + 1} (Fin n) → (LeftLocalization.slice (S.hom.app _ s)) _⦋0⦌),
      (∀ i, (LeftLocalization.sliceEdge (w i)).edge = (productLeg F i).edge) → ∀ i,
      ∃ q : SSet.Edge ((sliceEnd (S.hom.app _ s)).app _ ((sliceMap S.hom s).app _ (v i)))
          ((sliceEnd (S.hom.app _ s)).app _ (w i)),
        InfinityCat.IsInvertibleEdge q ∧
          edgeClass (LeftLocalization.sliceEdge ((sliceMap S.hom s).app _ (v i))) ≫ edgeClass q =
            edgeClass (LeftLocalization.sliceEdge (w i)) := by
    intro w hw i
    have hi : r.app _ (baseIndex.symm i) = nerveEquiv.symm
        (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)) :=
      ComposableArrows.ext₀ rfl
    let leg := nerve.edgeMk (Quiver.Hom.op ((productShapeCofan.{u} n).inj i))
    let e : SSet.Edge (identityArrow (S.hom.app _ s)) ((sliceMap S.hom s).app _ (v i)) :=
      ((leg.map φ).ofEq hφ₀ (congrArg (φ.app _) hi.symm)).map (sliceMap S.hom s) |>.ofEq
        (InfinityCat.sliceMap_identityArrow S.hom s) rfl
    refine edgeClass_of_edge_identityArrow e (LeftLocalization.sliceEdge (w i)) ?_
    rw [hw]
    have e₁ : φ ≫ sliceMap S.hom s ≫ sliceEnd (S.hom.app _ s) = F := by
      rw [sliceMap_sliceEnd, ← Category.assoc, hφ]
      exact Over.w l
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋1⦌)) leg.edge
  refine ⟨s, v, hs, fun w hw i => ?_, fun M hM hfib => ?_⟩
  · obtain ⟨q, hq, h⟩ := hclass w hw i
    exact (LeftLocalization.nonempty_edges_of_comp hq h).symm
  choose w hw₀ hw using fun i => exists_sliceEdge_eq
    ((productLeg F i).ofEq hs.symm rfl)
  have hw' : ∀ i, (LeftLocalization.sliceEdge (w i)).edge = (productLeg F i).edge := hw
  -- the lifted legs are epimorphisms with negligible overlaps
  have hepi : ∀ i, IsEpiArrow (v i) := fun i => by
    obtain ⟨q, hq, h⟩ := hclass w hw' i
    exact (isEpiArrow_sliceMap_iff hS _).1 (IsEpiArrow.of_comp q hq h
      (isEpiArrow_productLeg hE hF hs.symm w hw' i))
  let Z : Set ((LeftLocalization.slice s) _⦋0⦌) :=
    {z | IsStronglyFinal (S.hom.app _ ((sliceEnd s).app _ z))}
  have hover : ∀ i j, i ≠ j → receiving (v i) ∩ receiving (v j) ⊆ Z := by
    rintro i j hij z ⟨⟨a⟩, ⟨b⟩⟩
    obtain ⟨qi, hqi, hi⟩ := hclass w hw' i
    obtain ⟨qj, hqj, hj⟩ := hclass w hw' j
    obtain ⟨-, ⟨a'⟩⟩ := LeftLocalization.nonempty_edges_of_comp hqi hi
    obtain ⟨-, ⟨b'⟩⟩ := LeftLocalization.nonempty_edges_of_comp hqj hj
    have := isStronglyFinal_of_edges_productLegs hF hs.symm w hw' hij
      (nonempty_edge_trans a' (a.map (sliceMap S.hom s)))
      (nonempty_edge_trans b' (b.map (sliceMap S.hom s)))
    show IsStronglyFinal _
    rwa [← NatTrans.comp_app_apply, ← sliceMap_sliceEnd, NatTrans.comp_app_apply]
  have hf : ∀ x, (r ≫ φ).app _ x = v (baseIndex x) := fun x =>
    congrArg (fun y => φ.app _ (r.app _ y)) (baseIndex.symm_apply_apply x).symm
  have hset : sieve v =
      InfinityCat.fullSubcomplex (LeftLocalization.slice s)
        {z | ∃ x, Nonempty (SSet.Edge ((r ≫ φ).app _ x) z)} :=
    congrArg (InfinityCat.fullSubcomplex (LeftLocalization.slice s)) (Set.ext fun z =>
      ⟨fun ⟨i, h⟩ => ⟨baseIndex.symm i, h⟩,
        fun ⟨x, ⟨h⟩⟩ => ⟨baseIndex x, ⟨h.ofEq (hf x) rfl⟩⟩⟩)
  rw [hset, restricts_iff_isLocalAlong_cone (sliceEnd s) hM r φ hstar
    (hφ₀.symm ▸ isStronglyInitial_identityArrow s) isDiscrete_productBase Z
    (fun x => by
      suffices ∀ y, (r ≫ φ).app _ x = y → IsEpiArrow y → IsEpiArrow ((r ≫ φ).app _ x) from
        this _ (hf x) (hepi _)
      rintro _ rfl h
      exact h)
    (fun x y hxy => by
      rw [hf x, hf y]
      exact hover _ _ fun h => hxy (baseIndex.injective h))
    (fun z hz m u hu => hfib _ hz m u hu)]
  suffices ∀ (ψ : nerve (ProductShape.{u} n)ᵒᵖ ⟶ S.left), ψ = l.left →
      (IsLocalAlong (Over.homMk r rfl : Over.mk (r ≫ ψ) ⟶ Over.mk ψ) M ↔
        IsLocalAlong (Over.homMk r rfl : Over.mk (r ≫ l.left) ⟶ Over.mk l.left) M) from
    this _ hφ
  rintro _ rfl
  rfl

/-- **The covering sieves detect finite products.** -/
theorem restricts_product_of_covers {S : Over (animatedAlgebras k)} (hS : leftFibrations S.hom)
    (l : Over.mk F ⟶ S) {M : Over S.left} (hM : leftFibrations M.hom)
    (h : ∀ (s : S.left _⦋0⦌) (R : (LeftLocalization.slice (S.hom.app _ s)).Subcomplex),
      IsEtaleCover _ R →
      Restricts (subι (sliceEnd s) (R.preimage (sliceMap S.hom s))) M) :
    Restricts (Over.homMk (nerveMap WithTerminal.incl.op) rfl :
      Over.mk (nerveMap (WithTerminal.incl
        (C := Discrete (ULift.{u + 1} (Fin n)))).op ≫ l.left) ⟶ Over.mk l.left) M := by
  have := animatedAlgebras.quasicategory k
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  obtain ⟨s, v, hs, hv, hiff⟩ := exists_sieve_product hE hF hS l
  choose w hw₀ hw using fun i => exists_sliceEdge_eq ((productLeg F i).ofEq hs.symm rfl)
  have hcov : IsEtaleCover _ (sieve w) := Or.inr ⟨n, F, w, hF, hs.symm, hw, rfl⟩
  have hr := h s _ hcov
  rw [sieve_eq_of_edges (w := fun i => (sliceMap S.hom s).app _ (v i))
    (fun i => ⟨i, (hv w hw i).2⟩) (fun i => ⟨i, (hv w hw i).1⟩), preimage_sieve hS] at hr
  have : Mono (Over.homMk (nerveMap WithTerminal.incl.op) rfl :
      Over.mk (nerveMap (WithTerminal.incl
        (C := Discrete (ULift.{u + 1} (Fin n)))).op ≫ l.left) ⟶ Over.mk l.left).left :=
    mono_nerveMap_incl n
  refine (isLocalAlong_iff_restricts _ hM).1 ((hiff M hM fun z hz m u hu => ?_).1 hr)
  -- the empty product covers final algebras
  refine exists_filling_of_restricts_bot hM z ?_ m u hu
  let v₀ : ULift.{u + 1} (Fin 0) → (LeftLocalization.slice (S.hom.app _ z)) _⦋0⦌ := fun i =>
    i.down.elim0
  have h₀ : IsEtaleCover _ (sieve v₀) := Or.inr ⟨0, SSet.const (S.hom.app _ z), v₀,
    isProductDiagram_zero hz, InitialVertex.const_app_zero _ _, fun i => i.down.elim0, rfl⟩
  have hb : (sieve v₀).preimage (sliceMap S.hom z) = ⊥ := by
    refine le_antisymm (fun m' x hx => ?_) bot_le
    obtain ⟨i, -⟩ := hx (SimplexCategory.const ⦋0⦌ m'.unop 0)
    exact i.down.elim0
  exact hb ▸ h z _ h₀

/-- **Descent along covering sieves of finite products.** -/
theorem PreservesFiniteProductsOfPoints.restricts_sieve {V : Over (animatedAlgebras k)}
    (hV : leftFibrations V.hom) (hp : PreservesFiniteProductsOfPoints V)
    {b : (animatedAlgebras k) _⦋0⦌}
    (hb : F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))) = b)
    (v : ULift.{u + 1} (Fin n) → (LeftLocalization.slice b) _⦋0⦌)
    (hv : ∀ i, (LeftLocalization.sliceEdge (v i)).edge = (productLeg F i).edge) :
    Restricts (subι (sliceEnd b) (sieve v)) V := by
  have := animatedAlgebras.quasicategory k
  have hC : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.rlp _
  obtain ⟨s, v₁, hs, hv₁, hiff⟩ := exists_sieve_product hE hF hC
    (Over.homMk F (Category.comp_id F) : Over.mk F ⟶ Over.mk (𝟙 _))
  obtain rfl : s = b := hs.trans hb
  have e₁ : ∀ i, (sliceMap (𝟙 (animatedAlgebras k : SSet.{u + 1})) s).app _ (v₁ i) = v₁ i :=
    fun i => by
      rw [LeftLocalization.sliceMap_id]
      rfl
  rw [sieve_eq_of_edges (v := v) (w := v₁)
    (fun i => ⟨i, ⟨(hv₁ v hv i).2.some.ofEq (e₁ i) rfl⟩⟩)
    (fun i => ⟨i, ⟨(hv₁ v hv i).1.some.ofEq rfl (e₁ i)⟩⟩)]
  refine (hiff (Over.mk V.hom) hV fun z hz m u hu => ?_).2 (hp n F hF)
  obtain ⟨w, hw, hwu⟩ := SSet.IsLocalAlong.exists_extension_of_isEmpty
    (g := emptyProductInclusion z) hV (hp 0 _ (isProductDiagram_zero hz))
    (∂Δ[m] : (Δ[m] : SSet.{u + 1}).Subcomplex).ι (snd _ _ ≫ u) (by
      rw [Category.assoc]
      refine (congrArg (snd _ _ ≫ ·) hu).trans ?_
      exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)
  let pt : (nerve (ProductShape.{u} 0)ᵒᵖ : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (op WithTerminal.star)
  refine ⟨lift (SSet.const pt) (𝟙 _) ≫ w, ?_, ?_⟩
  · have := congrArg (lift (SSet.const pt) (𝟙 (∂Δ[m] : SSet.{u + 1})) ≫ ·) hwu
    dsimp at this
    rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, lift_snd, Category.id_comp,
      Category.id_comp] at this
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    exact this
  · refine (Category.assoc _ _ _).trans ((congrArg (lift (SSet.const pt) (𝟙 _) ≫ ·) hw).trans ?_)
    refine (lift_fst_assoc _ _ _).trans ((SSet.const_comp _ _).trans ?_)
    exact congrArg SSet.const (InitialVertex.const_app_zero _ _)

end SatakeTheory.RankOne.DerivedGeometry

end
