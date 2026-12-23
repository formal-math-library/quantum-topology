import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.AdicIsogenies
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.MapGerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SliceIsogenies

/-!
# Isogenies near a point

Let `G` and `X` be sheaves that are constant over a closed subset near a point, and vanish outside
it. Let the stalks of `X` be the quotients `O / ℓ ^ n`, and let those of `G` be nearly adic. Then
`G` is isogenous to a sum of copies of `X` near the point.

## Main definitions and results

* `WebsterWilliamson.InducesOnStalks a φ ψ`: the map of sheaves `φ` gives the map `ψ` of stalks.
* `WebsterWilliamson.exists_sliceIsogeny`: the isogeny.
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

section

variable {R : Type} [CommRing R] {G W H : Charts.WeilSheaf S F R} {P Q Q' : GeometricPoint S F}
  {n : ℕ}

/-- A map `φ` between the restrictions of two sheaves to a neighbourhood of a point induces the map
`ψ` between the stalks at the point. -/
def InducesOnStalks (a : Q ⟶ P)
    (φ : (Over.forget (Q.scheme.toChart n)).op ⋙ G.obj ⟶
      (Over.forget (Q.scheme.toChart n)).op ⋙ W.obj)
    (ψ : levelSystem G ⋙ P.toPoint.sheafFiber ⟶ levelSystem W ⋙ P.toPoint.sheafFiber) : Prop :=
  ∀ (i : ℕ) (h : i ≤ n) {Q' : GeometricPoint S F} (b : Q' ⟶ Q)
    (t : G.obj.obj (op (Q'.scheme.toChart i))),
      germ (levelSheaf W i) (b ≫ a) (φ.app (op (Over.mk (chartMap b.1 h))) t) =
        ψ.app (op i) (germ (levelSheaf G i) (b ≫ a) t)

variable {a : Q ⟶ P}
  {φ : (Over.forget (Q.scheme.toChart n)).op ⋙ G.obj ⟶
    (Over.forget (Q.scheme.toChart n)).op ⋙ W.obj}
  {ψ : levelSystem G ⋙ P.toPoint.sheafFiber ⟶ levelSystem W ⋙ P.toPoint.sheafFiber}

/-- The restriction to a smaller neighbourhood. -/
theorem InducesOnStalks.map (h : InducesOnStalks a φ ψ) (c : Q' ⟶ Q) :
    InducesOnStalks (c ≫ a)
      ((presheafHom G.obj W.obj).map (chartMap c.1 (le_refl n)).op φ) ψ := fun i hi Q'' b t ↦ by
  have h₁ := presheafHom_map_app (F := G.obj) (G := W.obj) (chartMap b.1 hi)
    (chartMap c.1 (le_refl n)) (chartMap (b ≫ c).1 hi) (chartMap_comp _ _ _ _) φ
  rw [h₁, ← Category.assoc]
  exact h i hi (b ≫ c) t

/-- Composites. -/
theorem InducesOnStalks.comp (h : InducesOnStalks a φ ψ)
    {φ' : (Over.forget (Q.scheme.toChart n)).op ⋙ W.obj ⟶
      (Over.forget (Q.scheme.toChart n)).op ⋙ H.obj}
    {ψ' : levelSystem W ⋙ P.toPoint.sheafFiber ⟶ levelSystem H ⋙ P.toPoint.sheafFiber}
    (h' : InducesOnStalks a φ' ψ') : InducesOnStalks a (φ ≫ φ') (ψ ≫ ψ') := fun i hi _ b t ↦
  (h' i hi b _).trans (congrArg (ψ'.app (op i)) (h i hi b t))

variable [IsNoetherianRing R] {D U : Set (PrimeSpectrum P.scheme.ring)} (hD : IsClosed D)
  (hU : IsOpen U) (hP : P.prime ∈ D ∩ U) (hG : ∀ i, IsConstantOver (D ∩ U) (levelSheaf G i))

include hD hU hP hG

/-- Finitely many maps between the stalks come from maps on a neighbourhood. -/
theorem exists_inducesOnStalks (hW : VanishesOutside D W)
    [∀ i, Module.FinitePresentation R (P.toPoint.sheafFiber.obj (levelSheaf W i) : ModuleCat.{0} R)]
    {ι : Type} [Finite ι]
    (ψ : ι → (levelSystem G ⋙ P.toPoint.sheafFiber ⟶ levelSystem W ⋙ P.toPoint.sheafFiber))
    (n : ℕ) : ∃ (Q : GeometricPoint S F) (a : Q ⟶ P)
      (φ : ι → ((Over.forget (Q.scheme.toChart n)).op ⋙ G.obj ⟶
        (Over.forget (Q.scheme.toChart n)).op ⋙ W.obj)), ∀ i, InducesOnStalks a (φ i) (ψ i) := by
  classical
  have := Fintype.ofFinite ι
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  choose Q a φ h using fun i ↦ exists_presheafHom hD hU hG hW .id hP n (ψ i)
  obtain ⟨T, hT⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image fun i ↦ Over.mk (a i))
  let b (i : ι) : T ⟶ Over.mk (a i) :=
    (hT (Finset.mem_image_of_mem (fun i ↦ Over.mk (a i)) (Finset.mem_univ i))).some
  refine ⟨T.left, T.hom, fun i ↦ (presheafHom G.obj W.obj).map
    (chartMap (b i).left.1 (le_refl n)).op (φ i), fun i ↦ ?_⟩
  rw [← Over.w (b i)]
  exact InducesOnStalks.map (fun j hj _ c t ↦ h i j hj c t) (b i).left

end

open GrothendieckTopology.Point.ofIsCofiltered in
/-- A point of an open part has neighbourhoods in it. -/
theorem exists_hom_point_mem {V : OpenPart S} {P : GeometricPoint S F} (hP : P.point ∈ V.1 F) :
    ∃ (Q : GeometricPoint S F) (_ : Q ⟶ P), Q.scheme.point ∈ V.1 Q.scheme.ring := by
  obtain ⟨Y, -, y, -, hY⟩ := exists_point_mem hP
    (fiberMk (U := Over.mk (𝟙 P)) (𝟙 P.scheme) : P.toPoint.fiber.obj P.scheme)
  obtain ⟨W, g, rfl⟩ := fiberMk_jointly_surjective y
  exact ⟨W.left, W.hom, point_mem_of_hom g (OpenPart.map g.algHom hY)⟩

variable {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] {ℓ : ℕ} (hℓ : (ℓ : O) ≠ 0)
  {G X : Charts.WeilSheaf S F O} {P : GeometricPoint S F}
  {D U : Set (PrimeSpectrum P.scheme.ring)} (hD : IsClosed D) (hU : IsOpen U)
  (hP : P.prime ∈ D ∩ U) (hG : ∀ i, IsConstantOver (D ∩ U) (levelSheaf G i))
  (hG' : VanishesOutside D G) (hX : ∀ i, IsConstantOver (D ∩ U) (levelSheaf X i))
  (hX' : VanishesOutside D X)

include hℓ hD hU hP hG hG' hX hX'

/-- Let the sheaves `G` and `X` be constant over a closed subset near the point `P`, and let them
vanish outside it. Let the stalks of `X` be the quotients of the ring, and let those of `G` be
nearly adic. Then some multiplication on `G` factors near `P` over a sum of copies of `X`. -/
theorem exists_sliceIsogeny (ε : levelSystem X ⋙ P.toPoint.sheafFiber ≅ adicQuotients ℓ O)
    (h : IsNearlyAdic (ℓ : O) (levelSystem G ⋙ P.toPoint.sheafFiber)) {V : OpenPart S}
    (hV : P.point ∈ V.1 F) : ∃ (ι : Type) (_ : Fintype ι) (r : O), r ≠ 0 ∧ ∀ n : ℕ,
    ∃ (Q : GeometricPoint S F) (_ : Q ⟶ P) (_ : Q.scheme.point ∈ V.1 Q.scheme.ring)
      (α : ι → ((Over.forget (Q.scheme.toChart n)).op ⋙ G.obj ⟶
        (Over.forget (Q.scheme.toChart n)).op ⋙ X.obj))
      (β : ι → ((Over.forget (Q.scheme.toChart n)).op ⋙ X.obj ⟶
        (Over.forget (Q.scheme.toChart n)).op ⋙ G.obj)), ∑ i, α i ≫ β i = r • 𝟙 _ := by
  obtain ⟨s, α₀, β₀, r, hr, h₀⟩ := h.exists_isogeny hℓ
  refine ⟨s, inferInstance, r, hr, fun n ↦ ?_⟩
  have (i : ℕ) :
      Module.FinitePresentation O (P.toPoint.sheafFiber.obj (levelSheaf X i) : ModuleCat.{0} O) :=
    have : Module.Finite O ((adicQuotients ℓ O).obj (op i)) :=
      .of_surjective (adicMk ℓ (op i)) (Submodule.mkQ_surjective _)
    have : Module.Finite O (P.toPoint.sheafFiber.obj (levelSheaf X i) : ModuleCat.{0} O) :=
      .equiv (ε.app (op i)).toLinearEquiv.symm
    Module.finitePresentation_of_finite O _
  have (i : ℕ) :
      Module.FinitePresentation O (P.toPoint.sheafFiber.obj (levelSheaf G i) : ModuleCat.{0} O) :=
    have : Finite (P.toPoint.sheafFiber.obj (levelSheaf G i) : ModuleCat.{0} O) :=
      h.finite_obj (op i)
    Module.finitePresentation_of_finite O _
  obtain ⟨Q₁, a₁, α, hα⟩ :=
    exists_inducesOnStalks hD hU hP hG hX' (fun i ↦ α₀ i ≫ ε.inv) n
  obtain ⟨Q₂, a₂, β, hβ⟩ :=
    exists_inducesOnStalks hD hU hP hX hG' (fun i ↦ ε.hom ≫ β₀ i) n
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨Q₀, c₁, c₂, -⟩ := IsCofilteredOrEmpty.cone_objs (Over.mk a₁) (Over.mk a₂)
  obtain ⟨Q₃, d, hd⟩ := exists_hom_point_mem ((point_mem_iff Q₀.hom).2 hV)
  let Q : Over P := Over.mk (d ≫ Q₀.hom)
  let b₁ : Q ⟶ Over.mk a₁ := Over.homMk d ≫ c₁
  let b₂ : Q ⟶ Over.mk a₂ := Over.homMk d ≫ c₂
  let α₁ (i : s) : (Over.forget (Q.left.scheme.toChart n)).op ⋙ G.obj ⟶
      (Over.forget (Q.left.scheme.toChart n)).op ⋙ X.obj :=
    (presheafHom G.obj X.obj).map (chartMap b₁.left.1 (le_refl n)).op (α i)
  let β₁ (i : s) : (Over.forget (Q.left.scheme.toChart n)).op ⋙ X.obj ⟶
      (Over.forget (Q.left.scheme.toChart n)).op ⋙ G.obj :=
    (presheafHom X.obj G.obj).map (chartMap b₂.left.1 (le_refl n)).op (β i)
  have h₁ (i : s) : InducesOnStalks Q.hom (α₁ i ≫ β₁ i) (α₀ i ≫ β₀ i) := by
    have h₁ := (hα i).map b₁.left
    have h₂ := (hβ i).map b₂.left
    have e₁ : b₁.left ≫ a₁ = Q.hom := Over.w b₁
    have e₂ : b₂.left ≫ a₂ = Q.hom := Over.w b₂
    rw [e₁] at h₁
    rw [e₂] at h₂
    simpa using h₁.comp h₂
  obtain ⟨Q', c, hc⟩ := exists_app_eq_zero hD hU hG hG' .id hP n Q.hom
    (∑ i, α₁ i ≫ β₁ i - r • 𝟙 _ : (Over.forget (Q.left.scheme.toChart n)).op ⋙ G.obj ⟶
      (Over.forget (Q.left.scheme.toChart n)).op ⋙ G.obj) fun j hj Q' b t ↦ by
    let u : ((Over.forget (Q.left.scheme.toChart n)).op ⋙ G.obj ⟶
        (Over.forget (Q.left.scheme.toChart n)).op ⋙ G.obj) →+
          (P.toPoint.sheafFiber.obj (levelSheaf G j) : ModuleCat.{0} O) :=
      { toFun φ := germ (levelSheaf G j) (b ≫ Q.hom) (φ.app (op (Over.mk (chartMap b.1 hj))) t)
        map_zero' := map_zero (germ (levelSheaf G j) (b ≫ Q.hom)).hom
        map_add' _ _ := map_add (germ (levelSheaf G j) (b ≫ Q.hom)).hom _ _ }
    let v : (levelSystem G ⋙ P.toPoint.sheafFiber ⟶ levelSystem G ⋙ P.toPoint.sheafFiber) →+
        (P.toPoint.sheafFiber.obj (levelSheaf G j) : ModuleCat.{0} O) :=
      { toFun ψ := ψ.app (op j) (germ (levelSheaf G j) (b ≫ Q.hom) t)
        map_zero' := rfl
        map_add' _ _ := rfl }
    have h₂ : u (r • 𝟙 _) = v (r • 𝟙 _) :=
      map_smul (germ (levelSheaf G j) (b ≫ Q.hom)).hom r t
    have h₃ : u (∑ i, α₁ i ≫ β₁ i) = v (∑ i, α₀ i ≫ β₀ i) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ h₁ i j hj b t
    exact (map_sub u _ _).trans (sub_eq_zero.2 (h₃.trans ((congrArg v h₀).trans h₂.symm)))
  let w : ((Over.forget (Q.left.scheme.toChart n)).op ⋙ G.obj ⟶
      (Over.forget (Q.left.scheme.toChart n)).op ⋙ G.obj) →+
        ((Over.forget (Q'.scheme.toChart n)).op ⋙ G.obj ⟶
          (Over.forget (Q'.scheme.toChart n)).op ⋙ G.obj) :=
    { toFun φ := (presheafHom G.obj G.obj).map (chartMap c.1 (le_refl n)).op φ
      map_zero' := rfl
      map_add' _ _ := rfl }
  refine ⟨Q', c ≫ Q.hom, point_mem_of_hom c.1 (OpenPart.map c.1.algHom hd),
    fun i ↦ (presheafHom G.obj X.obj).map (chartMap c.1 (le_refl n)).op (α₁ i),
    fun i ↦ (presheafHom X.obj G.obj).map (chartMap c.1 (le_refl n)).op (β₁ i), ?_⟩
  have h₂ := (map_sub w _ _).symm.trans hc
  rw [map_sum, sub_eq_zero] at h₂
  exact h₂

end WebsterWilliamson
