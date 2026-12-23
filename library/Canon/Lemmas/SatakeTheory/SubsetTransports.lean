import Canon.Lemmas.LanglandsTheory.Hecke.SquaresAgree
import Canon.Lemmas.SatakeTheory.SubsetFamily
import Canon.Lemmas.SatakeTheory.TransportPrisms

/-!
# Transports of elements and of subsets

Transports of elements are determined by their start, so two composite transports of elements over
triangles with one first side have this side in common.

## Main definitions

* `SatakeTheory.SubsetOver.singletons F`: the elements over the subsets.

## Main results

* `SatakeTheory.SubsetOver.exists_prisms`: the prisms of two composite transports of elements.
* `SatakeTheory.SubsetOver.eq_image_preimage_of_prisms`: pulling back and pushing forward subsets.
-/

universe u v w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory.SubsetOver

variable {B : Type u} [Category.{v} B] {F : B ⥤ Type u}

/-- A map from a cylinder to the category of elements is determined by its start and its image in
the base. -/
theorem elements_cylinder_ext {K : SSet.{max u v}} {h h' : K ⊗ Δ[1] ⟶ nerve F.Elements}
    (w : h ≫ nerveMap (CategoryOfElements.π F) = h' ≫ nerveMap (CategoryOfElements.π F))
    (h₀ : ι₀ ≫ h = ι₀ ≫ h') : h = h' := by
  have key : ∀ (n : SimplexCategoryᵒᵖ) (z : (K ⊗ Δ[1] : SSet.{max u v}).obj n),
      (h.app n z).obj 0 = (h'.app n z).obj 0 → h.app n z = h'.app n z := fun n z hz =>
    elements_simplex_ext F _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app w n) z) hz
  have vert : ∀ (g : K ⊗ Δ[1] ⟶ nerve F.Elements) (n : SimplexCategoryᵒᵖ)
      (z : (K ⊗ Δ[1] : SSet.{max u v}).obj n) (i : Fin (n.unop.len + 1)), (g.app n z).obj i =
        (g.app (op ⦋0⦌) ((K ⊗ Δ[1] : SSet.{max u v}).map
          (SimplexCategory.const ⦋0⦌ n.unop i).op z)).obj 0 := fun g n z i =>
    congrArg (fun x : ComposableArrows F.Elements 0 => x.obj 0)
      (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ n.unop i).op z).symm
  have vertex : ∀ (k : K _⦋0⦌) (j : Fin 2), (h.app _ (k, stdSimplex.obj₀Equiv.symm j)).obj 0 =
      (h'.app _ (k, stdSimplex.obj₀Equiv.symm j)).obj 0 := fun k j => by
    let e : (K ⊗ Δ[1] : SSet.{max u v}) _⦋1⦌ :=
      (K.σ 0 k, stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 0 j (Fin.zero_le j)))
    have he : ∀ i : Fin 2, (K ⊗ Δ[1] : SSet.{max u v}).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e = (k, stdSimplex.obj₀Equiv.symm (![0, j] i)) := by
      intro i
      refine Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun l => by fin_cases i <;> rfl)
      change K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (K.map (SimplexCategory.σ 0).op k) = k
      rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
        Functor.map_id_apply]
    have side : ∀ (g : K ⊗ Δ[1] ⟶ nerve F.Elements) (i : Fin 2), (g.app _ e).obj i =
        (g.app _ (k, stdSimplex.obj₀Equiv.symm (![0, j] i))).obj 0 := fun g i =>
      (vert g _ e i).trans (congrArg (fun x => (g.app (op ⦋0⦌) x).obj 0) (he i))
    have hs : (h.app _ e).obj 0 = (h'.app _ e).obj 0 :=
      (side h 0).trans ((congrArg (fun x : ComposableArrows F.Elements 0 => x.obj 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) k)).trans (side h' 0).symm)
    exact (side h 1).symm.trans ((congrArg (fun x : ComposableArrows F.Elements 1 => x.obj 1)
      (key _ e hs)).trans (side h' 1))
  ext n z
  refine key n z ((vert h n z 0).trans (Eq.trans ?_ (vert h' n z 0).symm))
  generalize (K ⊗ Δ[1] : SSet.{max u v}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op z = y
  obtain ⟨k, y⟩ := y
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  exact vertex k j

/-- The edge of a cylinder at a vertex. -/
abbrev edgeAt {K X : SSet.{w}} (h : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) : X _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)

/-- The constant family of simplices. -/
abbrev constSimplex (K : SSet.{w}) {X : SSet.{w}} {n : ℕ} (u : X _⦋n⦌) : K ⊗ Δ[n] ⟶ X :=
  snd _ _ ≫ SSet.yonedaEquiv.symm u

theorem constSimplex_comp (K : SSet.{w}) {X S : SSet.{w}} {n : ℕ} (u : X _⦋n⦌) (q : X ⟶ S) :
    constSimplex K u ≫ q = constSimplex K (q.app _ u) := by
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]

/-- A constant family has one edge at every vertex. -/
theorem edgeAt_constSimplex {K X : SSet.{w}} (u : X _⦋1⦌) (k : K _⦋0⦌) :
    edgeAt (constSimplex K u) k = u := by
  rw [edgeAt, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- The sides of a prism over a triangle of the base lie over the sides of the triangle. -/
theorem app_edgeAt_side {K X S : SSet.{w}} {q : X ⟶ S} {ρ : K ⊗ Δ[2] ⟶ X} {s : S _⦋2⦌}
    (h : ρ ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm s) (k : K _⦋0⦌) (i : Fin 3) :
    q.app _ (edgeAt (K ◁ stdSimplex.δ i ≫ ρ) k) = S.δ i s := by
  rw [edgeAt, ← component_comp, Category.assoc, h, whiskerLeft_snd_assoc, lift_snd_assoc,
    Category.id_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]

/-- Two prisms of a category with one first side are, at a vertex, two arrows after a common one. -/
theorem exists_legs {C : Type u} [Category.{v} C] {K : SSet.{max u v}} {y z : K ⊗ Δ[2] ⟶ nerve C}
    (h : K ◁ stdSimplex.δ 2 ≫ y = K ◁ stdSimplex.δ 2 ≫ z) (k : K _⦋0⦌) :
    ∃ (X M W V : C) (i : X ⟶ M) (j : M ⟶ W) (l : M ⟶ V),
      edgeAt (K ◁ stdSimplex.δ 2 ≫ z) k = ComposableArrows.mk₁ i ∧
      edgeAt (K ◁ stdSimplex.δ 0 ≫ y) k = ComposableArrows.mk₁ j ∧
      edgeAt (K ◁ stdSimplex.δ 1 ≫ y) k = ComposableArrows.mk₁ (i ≫ j) ∧
      edgeAt (K ◁ stdSimplex.δ 0 ≫ z) k = ComposableArrows.mk₁ l ∧
      edgeAt (K ◁ stdSimplex.δ 1 ≫ z) k = ComposableArrows.mk₁ (i ≫ l) := by
  have face : ∀ (ρ : K ⊗ Δ[2] ⟶ nerve C) (i : Fin 3),
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ ρ) =
        (nerve C).δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ ρ)) := fun ρ i => by
    rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
  obtain ⟨X, M, W, i, j, hy⟩ := ComposableArrows.mk₂_surjective
    (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ y))
  obtain ⟨X', M', V, i', l, hz⟩ := ComposableArrows.mk₂_surjective
    (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ z))
  have e := congrArg (fun h => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) h
  simp only [edgeAt, face] at e ⊢
  rw [hy, hz, nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at e
  obtain ⟨h₀, h₁, e⟩ := (mk₁_eq_mk₁_iff _ _).1 e
  subst h₀ h₁
  obtain rfl : i = i' := e.trans ((Category.id_comp _).trans (Category.comp_id _))
  refine ⟨X, M, W, V, i, j, l, ?_⟩
  rw [hy, hz]
  exact ⟨nerve.δ₂_mk₂_eq _ _, nerve.δ₀_mk₂_eq _ _, nerve.δ₁_mk₂_eq _ _, nerve.δ₀_mk₂_eq _ _,
    nerve.δ₁_mk₂_eq _ _⟩

variable {a b c d : B} {f : a ⟶ b} {h : b ⟶ c} {g : b ⟶ d}
  {x : Edge (X := nerve B) (nerveEquiv.symm a) (nerveEquiv.symm c)}
  {e : Edge (X := nerve B) (nerveEquiv.symm a) (nerveEquiv.symm d)}
  {τ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk h) x}
  {σ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) e}

variable (F) in
/-- The elements of a value of the functor. -/
abbrev elementsAt (b : B) : SSet.{max u v} :=
  fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b)

/-- **Composite transports of elements as subsets**: over two triangles with one first side they
have prisms with one first side, whose other sides are coCartesian; the second side over `h` is
Cartesian if the elements that it starts in are the only ones with their images. -/
theorem exists_prisms {P P' : elementsAt F a ⟶ elementsAt F b} {Q : elementsAt F b ⟶ elementsAt F c}
    {Q' : elementsAt F b ⟶ elementsAt F d} {α γ : elementsAt F a ⊗ Δ[1] ⟶ nerve F.Elements}
    (hα : IsCompositeTransport (nerveMap (CategoryOfElements.π F)) τ P Q α)
    (hγ : IsCompositeTransport (nerveMap (CategoryOfElements.π F)) σ P' Q' γ) :
    ∃ y z : elementsAt F a ⊗ Δ[2] ⟶ nerve (SubsetOver F),
      y ≫ nerveMap (forget F) = snd _ _ ≫ SSet.yonedaEquiv.symm τ.simplex ∧
      z ≫ nerveMap (forget F) = snd _ _ ≫ SSet.yonedaEquiv.symm σ.simplex ∧
      elementsAt F a ◁ stdSimplex.δ 1 ≫ y = α ≫ nerveMap (singleton F) ∧
      elementsAt F a ◁ stdSimplex.δ 1 ≫ z = γ ≫ nerveMap (singleton F) ∧
      elementsAt F a ◁ stdSimplex.δ 2 ≫ y = elementsAt F a ◁ stdSimplex.δ 2 ≫ z ∧
      IsCoCartesianTransformation (nerveMap (forget F)) (nerve.edgeMk g).edge
        (elementsAt F a ◁ stdSimplex.δ 0 ≫ z) ∧
      ((∀ y : F.obj a, F.map h ⁻¹' {F.map h (F.map f y)} = {F.map f y}) → ∀ k,
        SSet.IsCartesianEdge (nerveMap (forget F))
          (edgeAt (elementsAt F a ◁ stdSimplex.δ 0 ≫ y) k)) := by
  obtain ⟨y, i, j, hi, hi₀, -, -, -, -, hy, y₂, -, rfl⟩ := hα
  obtain ⟨z, i', j', hi', hi₀', -, -, -, -, hz, z₂, -, rfl⟩ := hγ
  have e : i = i' := elements_cylinder_ext (hi.1.trans hi'.1.symm) (hi₀.trans hi₀'.symm)
  refine ⟨y ≫ nerveMap (singleton F), z ≫ nerveMap (singleton F), hy, hz, rfl, rfl,
    congrArg (· ≫ nerveMap (singleton F)) (y₂.trans (e.trans z₂.symm)),
    ⟨?_, fun k => isCoCartesianEdge_singleton (edgeAt (_ ◁ stdSimplex.δ 0 ≫ z) k)⟩, fun H k => ?_⟩
  · refine (congrArg (elementsAt F a ◁ stdSimplex.δ 0 ≫ ·) hz).trans ?_
    rw [prism_face, σ.d₀]
  · obtain ⟨v, rfl⟩ := (fibreElementsEquiv F a (op ⦋0⦌)).symm.surjective k
    obtain ⟨X, M, W, -, i₀, j₀, -, k₁, k₂, k₃, -, -⟩ := exists_legs (y := y) (z := y) rfl
      ((fibreElementsEquiv F a (op ⦋0⦌)).symm v)
    have hX : X = F.elementsMk a v := congrArg nerveEquiv
      ((congrArg ((nerve F.Elements).δ 1) k₁).symm.trans ((δ_one_component _ _).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg (ι₀ ≫ ·) y₂).trans hi₀)
          (op ⦋0⦌)) _).trans (fibreElementsEquiv_symm_zero_val F a v))))
    have bi := (congrArg ((nerveMap (CategoryOfElements.π F)).app _) k₁).symm.trans
      ((app_edgeAt_side hy _ 2).trans τ.d₂)
    have bj := (congrArg ((nerveMap (CategoryOfElements.π F)).app _) k₂).symm.trans
      ((app_edgeAt_side hy _ 0).trans τ.d₀)
    obtain ⟨_, h₁, hi⟩ := (mk₁_eq_mk₁_iff i₀.1 f).1 ((nerveMap_app_mk₁ _ i₀).symm.trans bi)
    obtain ⟨_, h₂, hj⟩ := (mk₁_eq_mk₁_iff j₀.1 h).1 ((nerveMap_app_mk₁ _ j₀).symm.trans bj)
    subst hX
    obtain ⟨b', m⟩ := M
    obtain ⟨c', w⟩ := W
    obtain rfl : b' = b := h₁
    obtain rfl : c' = c := h₂
    have hi : i₀.1 = f := hi.trans ((Category.id_comp _).trans (Category.comp_id _))
    have hj : j₀.1 = h := hj.trans ((Category.id_comp _).trans (Category.comp_id _))
    obtain rfl : F.map f v = m := (congrArg (fun φ => F.map φ v) hi).symm.trans i₀.2
    obtain rfl : F.map h (F.map f v) = w :=
      (congrArg (fun φ => F.map φ (F.map f v)) hj).symm.trans j₀.2
    refine cast (congrArg (SSet.IsCartesianEdge _) ((congrArg ((nerveMap (singleton F)).app _)
      k₂).trans (nerveMap_app_mk₁ _ _)).symm) ((isCartesianEdge_iff _).2 ?_)
    exact (H v).symm.trans (congrArg (fun φ : b' ⟶ c' => F.map φ ⁻¹' _) hj.symm)

variable (F) in
/-- The elements of the values, with the map to the subsets that takes each as a subset. -/
def singletons : Under (Over.mk (nerveMap (CategoryOfElements.π F))) :=
  Under.mk (Over.homMk (nerveMap (singleton F)) rfl :
    Over.mk (nerveMap (CategoryOfElements.π F)) ⟶ Over.mk (nerveMap (forget F)))

/-- The start and the end of a composite transport of elements, as subsets. -/
theorem ends_singleton {P : elementsAt F a ⟶ elementsAt F b} {Q : elementsAt F b ⟶ elementsAt F c}
    {γ : elementsAt F a ⊗ Δ[1] ⟶ nerve F.Elements}
    (hγ : IsCompositeTransport (nerveMap (CategoryOfElements.π F)) τ P Q γ) (y : F.obj a) :
    (ι₀ ≫ γ ≫ nerveMap (singleton F)).app (op ⦋0⦌) ((fibreElementsEquiv F a _).symm y) =
        nerveEquiv.symm ⟨a, {y}⟩ ∧
      (ι₁ ≫ γ ≫ nerveMap (singleton F)).app (op ⦋0⦌) ((fibreElementsEquiv F a _).symm y) =
        nerveEquiv.symm ⟨c, {F.map h (F.map f y)}⟩ := by
  have := (isCoCartesianFibration_nerveMap_π F).1
  obtain ⟨-, h₀, h₁⟩ := LanglandsTheory.isCoCartesianTransformation_of_isCompositeTransport hγ
  obtain ⟨-, i, j, hi, hi₀, hi₁, hj, hj₀, hj₁, -⟩ := hγ
  have hP := IsAssociatedFunctor.app_fibreElementsEquiv_symm F ⟨i, hi, hi₀, hi₁⟩ y
  have hQ := IsAssociatedFunctor.app_fibreElementsEquiv_symm F ⟨j, hj, hj₀, hj₁⟩ (F.map f y)
  refine ⟨?_, ?_⟩
  · rw [← Category.assoc, h₀]
    exact (congrArg ((nerveMap (singleton F)).app _) (fibreElementsEquiv_symm_zero_val F a y)).trans
      (ComposableArrows.ext₀ rfl)
  · rw [← Category.assoc, h₁]
    exact (congrArg ((nerveMap (singleton F)).app _)
      ((congrArg Subtype.val ((congrArg (Q.app _) hP).trans hQ)).trans
        (fibreElementsEquiv_symm_zero_val F c _))).trans (ComposableArrows.ext₀ rfl)

/-- The transports that a canonical equivalence of elements compares are equal. -/
theorem transport'_eq {s t t' v : (nerve B) _⦋0⦌} {f : Edge s t} {g : Edge t v} {f' : Edge s t'}
    {g' : Edge t' v} {e : Edge s v} {σ : Edge.CompStruct f g e} {σ' : Edge.CompStruct f' g' e}
    (η : CanonicalEquivalence (nerveMap (CategoryOfElements.π F)) σ σ') :
    η.transport' = η.transport := by
  have := (isCoCartesianFibration_nerveMap_π F).1
  have h := LanglandsTheory.isCoCartesianTransformation_of_isCompositeTransport η.isComposite
  have h' := LanglandsTheory.isCoCartesianTransformation_of_isCompositeTransport η.isComposite'
  exact elements_cylinder_ext (h'.1.1.trans h.1.1.symm) (h'.2.1.trans h.2.1.symm)

/-- The transformation of transports that a canonical equivalence of elements stands for is
constant. -/
theorem constant_comparison {s t t' v : (nerve B) _⦋0⦌} {f : Edge s t} {g : Edge t v}
    {f' : Edge s t'} {g' : Edge t' v} {e : Edge s v} {σ : Edge.CompStruct f g e}
    {σ' : Edge.CompStruct f' g' e}
    (η : CanonicalEquivalence (nerveMap (CategoryOfElements.π F)) σ σ') :
    let K : SSet.{max u v} := fibre (nerveMap (CategoryOfElements.π F)) s
    let c := fst K Δ[1] ▷ Δ[1] ≫ η.transport
    ι₀ ▷ Δ[1] ≫ c = η.transport ∧ ι₁ ▷ Δ[1] ≫ c = η.transport' ∧
      ι₀ ≫ c = fst _ _ ≫ (fibre _ s).ι ∧ ι₁ ≫ c = η.hom ≫ (fibre _ v).ι := by
  have := (isCoCartesianFibration_nerveMap_π F).1
  have h := LanglandsTheory.isCoCartesianTransformation_of_isCompositeTransport η.isComposite
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← comp_whiskerRight_assoc, ι₀_fst, id_whiskerRight, Category.id_comp]
  · rw [← comp_whiskerRight_assoc, ι₁_fst, id_whiskerRight, Category.id_comp, transport'_eq]
  · rw [ι₀_comp_assoc, h.2.1]
  · rw [ι₁_comp_assoc, h.2.2]
    refine elements_cylinder_ext ?_ ?_
    · simp only [Category.assoc, fibre_ι_comp, SSet.comp_const]
    · rw [← Category.assoc, ι₀_fst, Category.id_comp, ← Category.assoc, η.ι₀_hom]

/-- **Pull, then push**: two prisms of subsets with one first side, a Cartesian second side over `h`
and a coCartesian one over `g` end in `W` and in the image of the preimage of `W`. -/
theorem eq_image_preimage_of_prisms {K : SSet.{max u v}} {y z : K ⊗ Δ[2] ⟶ nerve (SubsetOver F)}
    (hy : y ≫ nerveMap (forget F) = snd _ _ ≫ SSet.yonedaEquiv.symm τ.simplex)
    (hz : z ≫ nerveMap (forget F) = snd _ _ ≫ SSet.yonedaEquiv.symm σ.simplex)
    (e₂ : K ◁ stdSimplex.δ 2 ≫ y = K ◁ stdSimplex.δ 2 ≫ z)
    (hg : IsCoCartesianTransformation (nerveMap (forget F)) (nerve.edgeMk g).edge
      (K ◁ stdSimplex.δ 0 ≫ z))
    (hh : ∀ k, SSet.IsCartesianEdge (nerveMap (forget F)) (edgeAt (K ◁ stdSimplex.δ 0 ≫ y) k))
    (k : K _⦋0⦌) {W : Set (F.obj c)} {V : Set (F.obj d)}
    (hW : (ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ y).app _ k = nerveEquiv.symm (⟨c, W⟩ : SubsetOver F))
    (hV : (ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ z).app _ k = nerveEquiv.symm (⟨d, V⟩ : SubsetOver F)) :
    V = F.map g '' (F.map h ⁻¹' W) := by
  obtain ⟨_, ⟨b', M⟩, ⟨c', W'⟩, ⟨d', V'⟩, i, j, l, k₁, k₂, k₃, k₄, k₅⟩ := exists_legs e₂ k
  have ug := (isCoCartesianEdge_iff l).1 (cast (congrArg (IsCoCartesianEdge _) k₄) (hg.2 k))
  have uh := (isCartesianEdge_iff j).1 (cast (congrArg (SSet.IsCartesianEdge _) k₂) (hh k))
  have bj := (congrArg ((nerveMap (forget F)).app _) k₂).symm.trans
    ((app_edgeAt_side hy k 0).trans τ.d₀)
  have bl := (congrArg ((nerveMap (forget F)).app _) k₄).symm.trans
    ((app_edgeAt_side hz k 0).trans σ.d₀)
  have hW := ((congrArg ((nerve _).δ 0) k₃).symm.trans (δ_zero_component _ k)).trans hW
  have hV := ((congrArg ((nerve _).δ 0) k₅).symm.trans (δ_zero_component _ k)).trans hV
  cases (congrArg nerveEquiv hW : (⟨c', W'⟩ : SubsetOver F) = ⟨c, W⟩)
  cases (congrArg nerveEquiv hV : (⟨d', V'⟩ : SubsetOver F) = ⟨d, V⟩)
  obtain ⟨h₁, _, hj⟩ := (mk₁_eq_mk₁_iff j.1 h).1 ((nerveMap_app_mk₁ _ j).symm.trans bj)
  obtain rfl : b' = b := h₁
  obtain ⟨_, _, hl⟩ := (mk₁_eq_mk₁_iff l.1 g).1 ((nerveMap_app_mk₁ _ l).symm.trans bl)
  obtain rfl : j.1 = h := hj.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain rfl : l.1 = g := hl.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact ug.trans (congrArg _ uh)

/-- The transformation of transports that a canonical equivalence of an identity stands for is
constant. -/
theorem constant_comparison_id {S : SSet.{w}} [Quasicategory S] {s t t' v : S _⦋0⦌} {f : Edge s t}
    {g : Edge t v} {f' : Edge s t'} {g' : Edge t' v} {e : Edge s v} {σ : Edge.CompStruct f g e}
    {σ' : Edge.CompStruct f' g' e} (η : CanonicalEquivalence (𝟙 S) σ σ') :
    let c := constSimplex ((fibre (𝟙 S) s : SSet.{w}) ⊗ Δ[1]) e.edge
    ι₀ ▷ Δ[1] ≫ c = η.transport ∧ ι₁ ▷ Δ[1] ≫ c = η.transport' ∧
      ι₀ ≫ c = fst _ _ ≫ (fibre (𝟙 S) s).ι ∧ ι₁ ≫ c = η.hom ≫ (fibre (𝟙 S) v).ι := by
  have h := (LanglandsTheory.isCoCartesianTransformation_of_isCompositeTransport η.isComposite).1.1
  have h' := (LanglandsTheory.isCoCartesianTransformation_of_isCompositeTransport η.isComposite').1.1
  have key (v : S _⦋0⦌) : (fibre (𝟙 S) v).ι = SSet.const v :=
    (Category.comp_id _).symm.trans (fibre_ι_comp _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [whiskerRight_snd_assoc]
    exact h.symm.trans (Category.comp_id _)
  · rw [whiskerRight_snd_assoc]
    exact h'.symm.trans (Category.comp_id _)
  · rw [key, SSet.comp_const, ι₀_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_zero, e.src_eq]
  · rw [key, SSet.comp_const, ι₁_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_one, e.tgt_eq]

/-- The base, with the map to the subsets that a subfunctor gives. -/
def subsets (S : Subfunctor F) : Under (Over.mk (𝟙 (nerve B))) :=
  Under.mk (Over.homMk (nerveMap (ofSubfunctor S)) rfl :
    Over.mk (𝟙 (nerve B)) ⟶ Over.mk (nerveMap (forget F)))

variable (τ) in
/-- A subset between two values of a subfunctor gives a prism over the triangle of the arrows, with
coCartesian and Cartesian sides where it is an image and a preimage. -/
theorem exists_prism (K : SSet.{max u v}) (S : Subfunctor F) {M : Set (F.obj b)}
    (i : S.obj a ⊆ F.map f ⁻¹' M) (j : M ⊆ F.map h ⁻¹' S.obj c) :
    ∃ y : K ⊗ Δ[2] ⟶ nerve (SubsetOver F),
      y ≫ nerveMap (forget F) = constSimplex K τ.simplex ∧
      K ◁ stdSimplex.δ 1 ≫ y = constSimplex K x.edge ≫ nerveMap (ofSubfunctor S) ∧
      K ◁ stdSimplex.δ 2 ≫ y = constSimplex K (X := nerve (SubsetOver F))
        (ComposableArrows.mk₁ (⟨f, i⟩ : (⟨a, S.obj a⟩ : SubsetOver F) ⟶ ⟨b, M⟩)) ∧
      (S.obj c = F.map h '' M → IsCoCartesianTransformation (nerveMap (forget F))
        (nerve.edgeMk h).edge (K ◁ stdSimplex.δ 0 ≫ y)) ∧
      (M = F.map h ⁻¹' S.obj c → ∀ k,
        SSet.IsCartesianEdge (nerveMap (forget F)) (edgeAt (K ◁ stdSimplex.δ 0 ≫ y) k)) := by
  let i' : (⟨a, S.obj a⟩ : SubsetOver F) ⟶ ⟨b, M⟩ := ⟨f, i⟩
  let j' : (⟨b, M⟩ : SubsetOver F) ⟶ ⟨c, S.obj c⟩ := ⟨h, j⟩
  have hτ : ComposableArrows.mk₂ f h = τ.simplex :=
    nerve_ext_two ((nerve.δ₂_mk₂_eq f h).trans τ.d₂.symm) ((nerve.δ₀_mk₂_eq f h).trans τ.d₀.symm)
  let m : (nerve (SubsetOver F)) _⦋2⦌ := ComposableArrows.mk₂ i' j'
  have e₀ : K ◁ stdSimplex.δ 0 ≫ constSimplex K m = constSimplex K (nerve.edgeMk j').edge :=
    (prism_face m 0).trans (congrArg (constSimplex K) (nerve.δ₀_mk₂_eq i' j'))
  refine ⟨constSimplex K m, (constSimplex_comp K m _).trans (congrArg _ (Eq.trans ?_ hτ)), ?_,
    (prism_face m 2).trans (congrArg (constSimplex K) (nerve.δ₂_mk₂_eq i' j')),
    fun H => e₀ ▸ ⟨(constSimplex_comp K _ _).trans
      (congrArg (constSimplex K) (nerveMap_app_mk₁ _ j')), fun k => cast
        (congrArg _ (edgeAt_constSimplex _ k).symm) ((isCoCartesianEdge_iff j').2 H)⟩,
    fun H k => cast (congrArg _ ((congrArg (edgeAt · k) e₀).trans
      (edgeAt_constSimplex _ k)).symm) ((isCartesianEdge_iff j').2 H)⟩
  · exact ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine (prism_face m 1).trans ((congrArg (constSimplex K) ((nerve.δ₁_mk₂_eq i' j').trans
      ((nerveMap_app_mk₁ (ofSubfunctor S) (f ≫ h)).symm.trans (congrArg _ ?_)))).trans
        (constSimplex_comp K x.edge _).symm)
    exact (nerve.δ₁_mk₂_eq f h).symm.trans ((congrArg ((nerve B).δ 1) hτ).trans τ.d₁)

end SatakeTheory.SubsetOver
