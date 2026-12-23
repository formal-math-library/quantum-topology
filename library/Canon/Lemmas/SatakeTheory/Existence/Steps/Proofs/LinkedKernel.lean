import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.SatakeTheory.Existence.LinkedFamilies
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.NonzeroPart
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.StrataKernel

/-!
# Sheaves on spaces of linked families

Let the points of a prestack `U` be the points of a prestack `T` with a point of `B` for each label,
where linked labels have equal points.  Suppose that maps of sheaves on products `B × K` are
determined by their pullbacks along a constant section of `K`.  Then a morphism of sheaves on `U`
that vanishes at the constant families vanishes on every part where the links are decided.

## Main definitions and results

* `SatakeTheory.IsFamilyOf`: maps to `U` by their members.
* `SatakeTheory.map_eq_zero_of_decided`: vanishing where the links are decided.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {B T U V : Prestack k}

/-- Homotopic maps send the same morphisms of sheaves to zero. -/
theorem map_eq_zero_of_homotopy {f g : U ⟶ V} {H : U.points ⊗ Δ[1] ⟶ V.points}
    (hH : H ≫ V.proj = fst _ _ ≫ U.proj) (h₀ : ι₀ ≫ H = Hom.points f) (h₁ : ι₁ ≫ H = Hom.points g)
    {M N : SheafHomotopy V} {φ : M ⟶ N} (hφ : (sheafHomotopyMap f).map φ = 0) :
    (sheafHomotopyMap g).map φ = 0 := by
  have := quasicategory_dgAlgebra k
  have h : AreNaturallyEquivalent (underlyingPullback f) (underlyingPullback g) :=
    ⟨pullbackHomotopy H hH, lift_const_pullbackHomotopy f H hH _ h₀,
      lift_const_pullbackHomotopy g H hH _ h₁,
      isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k) H hH⟩
  obtain ⟨e⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh V)
    (hD := isStableCategory_qcoh U) h
  change (StableHomotopy.map _ _ (underlyingPullback g)).map φ = 0
  change (StableHomotopy.map _ _ (underlyingPullback f)).map φ = 0 at hφ
  rw [← NatIso.naturality_1 e φ, hφ, Limits.zero_comp, Limits.comp_zero]

/-- A faithful pullback sends only zero to zero. -/
theorem eq_zero_of_faithful {f : U ⟶ V} (hf : (sheafHomotopyMap f).Faithful)
    {M N : SheafHomotopy V} {φ : M ⟶ N} (hφ : (sheafHomotopyMap f).map φ = 0) : φ = 0 :=
  hf.map_injective (hφ.trans ((isExactFunctor_sheafHomotopyMap f).map_zero M N).symm)

section Linked

variable {J : Type} {Λ : J → J → Set (T.points _⦋0⦌)}
  (e : U.points ≅ (linkedFamilies B.proj T.proj Λ : SSet.{u + 1}))

/-- A map to linked families over `T` is given by a map to `T` and its members. -/
structure IsFamilyOf (f : V ⟶ U) (v : V ⟶ T) (b : J → (V ⟶ B)) : Prop where
  proj_eq : Hom.points f ≫ e.hom ≫ linkedFamilies.proj B.proj T.proj Λ = Hom.points v
  member_eq (j : J) :
    Hom.points f ≫ e.hom ≫ linkedFamilies.member B.proj T.proj Λ j = Hom.points (b j)

variable {e} {W : Prestack k} {v : V ⟶ T} {b : J → (V ⟶ B)}

omit [CharZero k] in
theorem IsFamilyOf.comp {f : V ⟶ U} (h : IsFamilyOf e f v b) (g : W ⟶ V) :
    IsFamilyOf e (g ≫ f) (g ≫ v) fun j => g ≫ b j :=
  ⟨(Category.assoc _ _ _).trans (congrArg (Hom.points g ≫ ·) h.proj_eq),
    fun j => (Category.assoc _ _ _).trans (congrArg (Hom.points g ≫ ·) (h.member_eq j))⟩

omit [CharZero k] in
theorem IsFamilyOf.unique {f f' : V ⟶ U} (h : IsFamilyOf e f v b) (h' : IsFamilyOf e f' v b) :
    f = f' :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((cancel_mono e.hom).1 (linkedFamilies.hom_ext
    ((Category.assoc _ _ _).trans ((h.proj_eq.trans h'.proj_eq.symm).trans
      (Category.assoc _ _ _).symm))
    fun j => (Category.assoc _ _ _).trans (((h.member_eq j).trans (h'.member_eq j).symm).trans
      (Category.assoc _ _ _).symm))))

omit [CharZero k] in
theorem exists_isFamilyOf (he : e.hom ≫ linkedFamilies.proj B.proj T.proj Λ ≫ T.proj = U.proj)
    (h : ∀ (i j : J) {n : SimplexCategoryᵒᵖ} (x : V.points.obj n),
      (Hom.points v).app n x ∈ (InfinityCat.fullSubcomplex T.points (Λ i j)).obj n →
        (Hom.points (b i)).app n x = (Hom.points (b j)).app n x) :
    ∃ f : V ⟶ U, IsFamilyOf e f v b := by
  let l := linkedFamilies.lift (b := B.proj) (v := T.proj) (Hom.points v)
    (fun j => Hom.points (b j)) (fun j => by rw [Hom.points_proj, Hom.points_proj]) h
  have hl : (l ≫ e.inv) ≫ e.hom = l := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  refine ⟨ObjectProperty.homMk (Over.homMk (l ≫ e.inv) ?_), ?_, fun j => ?_⟩
  · change (l ≫ e.inv) ≫ U.proj = V.proj
    rw [← he, ← Category.assoc _ e.hom, hl]
    exact Hom.points_proj v
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hl)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hl)

variable {π : point k ⟶ B}

/-- **From constant members to all.** -/
theorem IsFamilyOf.map_eq_zero
    (hπ : ∀ K : Prestack k, (sheafHomotopyMap (Prestack.prod.lift (toPoint K ≫ π) (𝟙 K))).Faithful)
    (he : e.hom ≫ linkedFamilies.proj B.proj T.proj Λ ≫ T.proj = U.proj)
    {Q : Type} [Finite Q] {c : J → Q}
    (hc : ∀ i j x, (Hom.points v).app _ x ∈ Λ i j → c i = c j) {f₀ : V ⟶ U}
    (h₀ : IsFamilyOf e f₀ v fun _ => toPoint V ≫ π) {M N : SheafHomotopy U} {φ : M ⟶ N}
    (hφ : (sheafHomotopyMap f₀).map φ = 0) {f : V ⟶ U} {b : Q → (V ⟶ B)}
    (hf : IsFamilyOf e f v fun j => b (c j)) : (sheafHomotopyMap f).map φ = 0 := by
  classical
  have := Fintype.ofFinite Q
  have key (S : Finset Q) : ∀ (b : Q → (V ⟶ B)) (_ : ∀ q ∉ S, b q = toPoint V ≫ π) (f : V ⟶ U),
      (IsFamilyOf e f v fun j => b (c j)) → (sheafHomotopyMap f).map φ = 0 := by
    induction S using Finset.induction with
    | empty =>
      intro b hb f hf
      obtain rfl : f₀ = f := h₀.unique (by
        simpa only [hb _ (Finset.notMem_empty _)] using hf)
      exact hφ
    | insert q S hq ih =>
      intro b hb f hf
      obtain ⟨f', hf'⟩ := exists_isFamilyOf (e := e) (v := prod.snd B V ≫ v)
        (b := fun j => if c j = q then prod.fst B V else prod.snd B V ≫ b (c j)) he
        fun i j n x hx => by
          have h := hx (SimplexCategory.const ⦋0⦌ n.unop 0)
          rw [← NatTrans.naturality_apply] at h
          rw [hc i j _ h]
      have h (x : V ⟶ B) : IsFamilyOf e (prod.lift x (𝟙 V) ≫ f') v
          fun j => if c j = q then x else b (c j) := by
        have h := hf'.comp (prod.lift x (𝟙 V))
        rw [← Category.assoc, prod.lift_snd, Category.id_comp] at h
        refine ⟨h.1, fun j => (h.2 j).trans (congrArg (fun m => Hom.points m) ?_)⟩
        split_ifs
        · exact prod.lift_fst _ _
        · rw [← Category.assoc, prod.lift_snd, Category.id_comp]
      have h₁ := ih (fun q' => if q' = q then toPoint V ≫ π else b q') (fun q' hq' => by
        split_ifs with h'
        · rfl
        · exact hb q' (by simp [h', hq'])) _ (h _)
      obtain rfl : prod.lift (b q) (𝟙 V) ≫ f' = f := (h (b q)).unique
        ⟨hf.1, fun j => (hf.2 j).trans (congrArg (fun m => Hom.points m) (by
          split_ifs with h'
          exacts [congrArg b h', rfl]))⟩
      rw [sheafHomotopyMap_comp] at h₁ ⊢
      rw [Functor.comp_map, eq_zero_of_faithful (hπ V) h₁,
        (isExactFunctor_sheafHomotopyMap _).map_zero]
  exact key Finset.univ b (fun q hq => (hq (Finset.mem_univ q)).elim) f hf

/-- **Members that agree over nonzero algebras.** -/
theorem IsFamilyOf.map_eq_zero_of_nonzero
    (he : e.hom ≫ linkedFamilies.proj B.proj T.proj Λ ≫ T.proj = U.proj)
    (hB : PreservesFiniteProductsOfPoints B.obj)
    (hΛ : ∀ i j x, (Hom.points v).app _ x ∈ Λ i j →
      Nontrivial (pointRing (animatedAlgebras.piZero k) V.proj x))
    {b' : J → (V ⟶ B)} (hb : ∀ j, (nonzeroPart V.proj).ι ≫ Hom.points (b j) =
      (nonzeroPart V.proj).ι ≫ Hom.points (b' j)) {f f' : V ⟶ U} (hf : IsFamilyOf e f v b)
    (hf' : IsFamilyOf e f' v b') {M N : SheafHomotopy U} {φ : M ⟶ N}
    (hφ : (sheafHomotopyMap f).map φ = 0) : (sheafHomotopyMap f').map φ = 0 := by
  have := animatedAlgebras.quasicategory k
  have := V.property.innerFibration
  have : Quasicategory V.points := quasicategory_of_innerFibration V.proj
  choose H h₀ h₁ hH hj using fun j => exists_homotopy_of_restricts
    (restricts_nonzeroPart (isEquivalence_toAnimated k) B.property hB V.proj)
    (f := (b j).hom) (g := (b' j).hom) (Over.OverMorphism.ext (hb j))
  have hl : ∀ (i j : J) {n : SimplexCategoryᵒᵖ} (x : (V.points ⊗ Δ[1] : SSet.{u + 1}).obj n),
      (fst _ _ ≫ Hom.points v).app n x ∈ (InfinityCat.fullSubcomplex T.points (Λ i j)).obj n →
        (H i).app n x = (H j).app n x := fun i j n x hx => by
    have hx' : x.1 ∈ (nonzeroPart V.proj).obj n := fun y => hΛ i j _ (by
      rw [NatTrans.naturality_apply]
      exact hx y)
    have h : ∀ j, (H j).app n x = (Hom.points (b j)).app n x.1 := fun j =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (hj j) n)
        ((⟨x.1, hx'⟩, x.2) : ((nonzeroPart V.proj : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).obj n)
    have h' : ∀ j, (Hom.points (b j)).app n x.1 =
        (linkedFamilies.member B.proj T.proj Λ j).app n ((Hom.points f ≫ e.hom).app n x.1) :=
      fun j => (ConcreteCategory.congr_hom (NatTrans.congr_app (hf.member_eq j) n) x.1).symm
    rw [h, h, h', h']
    refine linkedFamilies.member_app_eq _ ?_
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hf.proj_eq n) x.1
    exact this ▸ hx
  let G := linkedFamilies.lift (b := B.proj) (v := T.proj) (fst _ _ ≫ Hom.points v) H
    (fun j => (hH j).trans ((congrArg (fst _ _ ≫ ·) (Hom.points_proj v).symm).trans
      (Category.assoc _ _ _).symm)) hl
  have hG : (G ≫ e.inv) ≫ e.hom = G := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  have key {ε : V.points ⟶ V.points ⊗ Δ[1]} (hε : ε ≫ fst _ _ = 𝟙 _) {c : J → (V ⟶ B)} {g : V ⟶ U}
      (hg : IsFamilyOf e g v c) (hc : ∀ j, ε ≫ H j = Hom.points (c j)) :
      ε ≫ G ≫ e.inv = Hom.points g := by
    have hε' : (ε ≫ G ≫ e.inv) ≫ e.hom = ε ≫ G :=
      (Category.assoc _ _ _).trans (congrArg (ε ≫ ·) hG)
    refine (cancel_mono e.hom).1 (hε'.trans (linkedFamilies.hom_ext ?_ fun j => ?_))
    · refine Eq.trans ?_ (hg.proj_eq.symm.trans (Category.assoc _ _ _).symm)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hε).trans (Category.id_comp _))
    · exact (hc j).trans ((hg.member_eq j).symm.trans (Category.assoc _ _ _).symm)
  refine map_eq_zero_of_homotopy (H := G ≫ e.inv) ?_ (key (ι₀_fst _) hf h₀)
    (key (ι₁_fst _) hf' h₁) hφ
  rw [← he, ← Category.assoc _ e.hom, hG]
  exact (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (Hom.points_proj v))

/-- **Where the links are decided** a morphism vanishes as soon as it does at constant members. -/
theorem map_eq_zero_of_decided [Finite J]
    (hπ : ∀ K : Prestack k, (sheafHomotopyMap (prod.lift (toPoint K ≫ π) (𝟙 K))).Faithful)
    (he : e.hom ≫ linkedFamilies.proj B.proj T.proj Λ ≫ T.proj = U.proj)
    (hB : PreservesFiniteProductsOfPoints B.obj) {s : T ⟶ U}
    (hs : IsFamilyOf e s (𝟙 T) fun _ => toPoint T ≫ π) {p : U ⟶ T}
    (hp : Hom.points p = e.hom ≫ linkedFamilies.proj B.proj T.proj Λ) {r : V ⟶ U} {R : Setoid J}
    (h₁ : ∀ i j x, (Hom.points (r ≫ p)).app _ x ∈ Λ i j →
      R i j ∧ Nontrivial (pointRing (animatedAlgebras.piZero k) V.proj x))
    (h₂ : ∀ i j x, R i j → Nontrivial (pointRing (animatedAlgebras.piZero k) V.proj x) →
      (Hom.points (r ≫ p)).app _ x ∈ Λ i j) {M N : SheafHomotopy U} {φ : M ⟶ N}
    (hφ : (sheafHomotopyMap s).map φ = 0) : (sheafHomotopyMap r).map φ = 0 := by
  let m (j : J) : U ⟶ B := ObjectProperty.homMk (Over.homMk
    (e.hom ≫ linkedFamilies.member B.proj T.proj Λ j) (by
      change (e.hom ≫ linkedFamilies.member B.proj T.proj Λ j) ≫ B.proj = U.proj
      rw [Category.assoc, linkedFamilies.member_comp, he]))
  have hr : IsFamilyOf e r (r ≫ p) fun j => r ≫ m j :=
    ⟨congrArg (Hom.points r ≫ ·) hp.symm, fun _ => rfl⟩
  obtain ⟨f, hf⟩ := exists_isFamilyOf (e := e) (v := r ≫ p)
    (b := fun j => r ≫ m (Quotient.mk R j).out) he fun i j n x hx => by
      have h := hx (SimplexCategory.const ⦋0⦌ n.unop 0)
      rw [← NatTrans.naturality_apply] at h
      rw [show Quotient.mk R i = Quotient.mk R j from Quotient.sound (h₁ i j _ h).1]
  have hc : (r ≫ p) ≫ toPoint T = toPoint V :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Hom.points_proj (r ≫ p)))
  have h₀ := hs.comp (r ≫ p)
  rw [← Category.assoc, hc, Category.comp_id] at h₀
  refine IsFamilyOf.map_eq_zero_of_nonzero he hB (fun i j x hx => (h₁ i j x hx).2) (fun j => ?_)
    hf hr (IsFamilyOf.map_eq_zero hπ he (c := Quotient.mk R)
      (fun i j x hx => Quotient.sound (h₁ i j x hx).1) h₀ ?_ (b := fun q => r ≫ m q.out) hf)
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine linkedFamilies.member_app_eq (b := B.proj) (v := T.proj)
      ((Hom.points r ≫ e.hom).app n x.1) fun y => ?_
    have h := h₂ _ j _ (Quotient.mk_out j) (x.2 y)
    rw [NatTrans.naturality_apply] at h
    exact (congrArg (fun z => T.points.map y.op (z.app n ((Hom.points r).app n x.1)) ∈ Λ _ j) hp).mp
      h
  · rw [sheafHomotopyMap_comp, Functor.comp_map, hφ, (isExactFunctor_sheafHomotopyMap _).map_zero]

end Linked

end SatakeTheory

end
