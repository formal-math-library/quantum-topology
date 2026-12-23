/-
Maps of algebras as transformations of their diagrams.
-/
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.MapPaths

/-!
# Maps of algebras as transformations

A map between two algebras with `n` compatible multiplications in the rows of a bicategory is a
transformation between their diagrams.  It is an identity over the sides if the map has fixed ends.

## Main results

* `PrTensor.AlgebraPoints.exists_curry_mapDiagram_eq`: the transformation of a map with fixed ends.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial SSet MonoidalCategory Opposite Bicategory Published2.DuskinNerve
open CartesianMonoidalCategory (fst)
open InfinityCat HigherCat HigherCat.Bridge
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictMap)

namespace PrTensor.AlgebraPoints

/-- A transformation is an identity over the parts of the shape over which its diagram is
constant. -/
theorem exists_restrictMap_eq_of_comap {B : Type v} [Bicategory.{w, w'} B] {S A : SSet.{u}}
    {X Y : Diagrams S B} {σ : X ⟶ Y} {M : Diagram (S ⊗ Δ[1]) B} (hM : curry M = arrowDiagram σ)
    {g : A ⟶ S} {V : Diagram A B} (h : M.comap (g ▷ Δ[1]) = V.comap (fst A Δ[1])) :
    ∃ h, restrictMap g σ = eqToHom h := by
  have key : arrowDiagram.{u} (restrictMap g σ) = arrowDiagram (𝟙 (⟨V⟩ : Diagrams A B)) := by
    rw [← restrictDiagram_arrowDiagram, ← hM]
    exact (curry_comap_whiskerRight g M).symm.trans ((congrArg curry h).trans (curry_comap_fst ⟨V⟩))
  have h' (p : Fin 2) := congrArg (fun W : Diagram (Δ[1] : SSet.{u}) (Diagrams A B) =>
    W.obj (SSet.stdSimplex.obj₀Equiv.symm p)) key
  have h₂ : restrictMap g σ ≍ 𝟙 (⟨V⟩ : Diagrams A B) :=
    congr_arg_heq (fun W : Diagram (Δ[1] : SSet.{u}) (Diagrams A B) => W.map edge₁) key
  have h₃ {Z Z' V : Diagrams A B} (h : Z = V) (h' : Z' = V) {τ : Z ⟶ Z'} (hτ : τ ≍ 𝟙 V) :
      ∃ h, τ = eqToHom h := by
    subst h h' hτ
    exact ⟨rfl, rfl⟩
  exact h₃ (h' 0) (h' 1) h₂

section Indices

/-- A map to an entry of a multi-index is a map of multi-indices. -/
theorem exists_map_of_entry {N : ℕ} (K : Fin N → SimplexCategory) (d : Fin N) {a : SimplexCategory}
    (f : a ⟶ K d) : ∃ (K' : Fin N → SimplexCategory) (w : K' ⟶ K) (e : a ≅ K' d),
      e.hom ≫ w d = f ∧ ∀ i ≠ d, IsIso (w i) := by
  have h₀ : a = Function.update K d a d := (Function.update_self d a K).symm
  have h₁ {i : Fin N} (hi : i ≠ d) : Function.update K d a i = K i := Function.update_of_ne hi a K
  refine ⟨Function.update K d a, fun i => if h : i = d then eqToHom (h ▸ h₀.symm) ≫ f ≫
    eqToHom (congrArg K h.symm) else eqToHom (h₁ h), eqToIso h₀, ?_, fun i hi => ?_⟩
  · simp
  · simp only [hi, dite_false]
    infer_instance

variable {n : ℕ} {K : Fin (n + 1 + 1) → SimplexCategory} {I I' : Fin n → SimplexCategory}

/-- A map of the entries in the directions of the algebras is a map of multi-indices. -/
theorem exists_algebraIndex_map (γ : I ≅ algebraIndex K) (f : I' ⟶ I) :
    ∃ (K' : Fin (n + 1 + 1) → SimplexCategory) (w : K' ⟶ K) (γ' : I' ≅ algebraIndex K'),
      γ'.hom ≫ (initFunctor n).map ((takeFunctor (n + 1) 1).map w) ≫ γ.inv = f ∧
        IsIso (w (Fin.last n).castSucc) ∧ IsIso (w (Fin.last (n + 1))) := by
  obtain ⟨K', rfl, h₁, h₂⟩ : ∃ K' : Fin (n + 1 + 1) → SimplexCategory, algebraIndex K' = I' ∧
      K' (Fin.last n).castSucc = K (Fin.last n).castSucc ∧
        K' (Fin.last (n + 1)) = K (Fin.last (n + 1)) := by
    refine ⟨Fin.snoc (Fin.snoc I' (K (Fin.last n).castSucc)) (K (Fin.last (n + 1))),
      funext fun i => ?_, ?_, ?_⟩
    · exact (Fin.snoc_castSucc (α := fun _ => SimplexCategory) _ _ i.castSucc).trans
        (Fin.snoc_castSucc _ _ i)
    · exact (Fin.snoc_castSucc (α := fun _ => SimplexCategory) _ _ (Fin.last n)).trans
        (Fin.snoc_last _ _)
    · exact Fin.snoc_last _ _
  have hw {x y : SimplexCategory} {f : x ⟶ y} (hxy : x = y) (hf : f = eqToHom hxy) : IsIso f := by
    rw [hf]
    infer_instance
  refine ⟨K', fun a => Fin.lastCases (eqToHom h₂) (fun a => Fin.lastCases (eqToHom h₁)
    (fun i => f i ≫ γ.hom i) a) a, Iso.refl _, funext fun i => ?_,
      hw h₁ ((Fin.lastCases_castSucc _).trans Fin.lastCases_last), hw h₂ Fin.lastCases_last⟩
  have h := (Fin.lastCases_castSucc (motive := fun a => K' a ⟶ K a) (last := eqToHom h₂)
    (cast := fun a => Fin.lastCases (eqToHom h₁) (fun i => f i ≫ γ.hom i) a) i.castSucc).trans
      (Fin.lastCases_castSucc _)
  refine (Category.id_comp _).trans ((congrArg (· ≫ γ.inv i) h).trans
    ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (f i ≫ ·) (congrFun γ.hom_inv_id i)).trans (Category.comp_id _)

end Indices

/-- A map of products to a product with a point factors through the projection. -/
theorem exists_tensorHom_map_eq {C C' : SSet.{u}} {a b : SimplexCategory} (hb : b = ⦋0⦌)
    (g : C' ⟶ C) (f : a ⟶ b) : ∃ h : C' ⟶ C ⊗ SSet.stdSimplex.obj b,
      g ⊗ₘ SSet.stdSimplex.map f = fst _ (SSet.stdSimplex.obj a) ≫ h := by
  subst hb
  refine ⟨CartesianMonoidalCategory.lift g (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)),
    CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [CartesianMonoidalCategory.tensorHom_fst, Category.assoc, CartesianMonoidalCategory.lift_fst]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The inclusion at a vertex followed by a map of the second factor. -/
theorem inclAt_comp_whiskerLeft (A : SSet.{u}) {C C' : SSet.{u}} (f : C ⟶ C') (v : C _⦋0⦌) :
    inclAt A v ≫ A ◁ f = inclAt A (f.app _ v) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp [inclAt]) (by simp [inclAt])

/-- The inclusion at a vertex followed by a map of both factors. -/
theorem inclAt_comp_tensorHom {A A' C C' : SSet.{u}} (f : A ⟶ A') (g : C ⟶ C') (v : C _⦋0⦌) :
    inclAt A v ≫ (f ⊗ₘ g) = f ≫ inclAt A' (g.app _ v) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp [inclAt]) (by simp [inclAt])

/-- A diagram on a cylinder is constant over a map if it is so up to an isomorphism of the edge. -/
theorem comap_eq_of_whiskerLeft {B : Type v} [Bicategory.{w, w'} B] {A L : SSet.{u}}
    {a : SimplexCategory} {M : Diagram (L ⊗ Δ[1]) B} {f : a ⟶ ⦋1⦌} (hf : IsIso f) {g : A ⟶ L}
    {V : Diagram A B} (h : M.comap (A ◁ SSet.stdSimplex.map f ≫ g ▷ Δ[1]) = V.comap (fst A _)) :
    M.comap (g ▷ Δ[1]) = V.comap (fst A Δ[1]) :=
  comap_injective (isIso_whiskerLeft_map A hf) (h.trans (congrArg (fun φ => V.comap φ)
    (CartesianMonoidalCategory.whiskerLeft_fst _ _).symm))

section Sides

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ} {K : Fin (n + 1 + 1) → SimplexCategory}
  {I I' : Fin n → SimplexCategory} {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  (j : X ⟶ (rowsAmbient (rows B) n).obj (1 : ℕ)) (γ : I ≅ algebraIndex K) (δ : ⦋1⦌ ≅ mapLength K)

/-- A diagram of chains that comes from a diagram of chains of length zero is constant. -/
theorem eq_constDiagram_of_reindex {S S₀ : SSet.{u}} {l l' l₀ : SimplexCategory} {f : l' ⟶ l}
    (hf : IsIso f) {g : l' ⟶ l₀} (hl : l₀ = ⦋0⦌) {D : Diagram S (Chains B l)}
    {D₀ : Diagram S₀ (Chains B l₀)} {φ : S ⟶ S₀}
    (h : Chains.reindex f D = Chains.reindex g (D₀.comap φ)) :
    D = (Chains.constDiagram l (Chains.eval 0 D₀)).comap φ := by
  subst hl
  obtain ⟨N, rfl⟩ : ∃ N, D₀ = Chains.constDiagram ⦋0⦌ N :=
    ⟨_, (Supplements.constDiagram_eval D₀).symm⟩
  have h' : Chains.reindex (inv f ≫ f) D = (Chains.constDiagram l N).comap φ :=
    congrArg (Chains.reindex (inv f)) h
  rwa [IsIso.inv_hom_id] at h'

/-- The first diagram of a diagram of chains that is constant over a map. -/
theorem comap_eval_eq {S S' S₀ : SSet.{u}} {l : SimplexCategory} {D : Diagram S (Chains B l)}
    {φ : S' ⟶ S} {V : Diagram S₀ B} {ψ : S' ⟶ S₀}
    (h : D.comap φ = (Chains.constDiagram l V).comap ψ) :
    (Chains.eval 0 D).comap φ = V.comap ψ :=
  congrArg (Chains.eval 0) h

/-- The diagram of a chain of maps with degenerate ends is constant over the sides of the
algebras. -/
theorem exists_comap_pointDiagram_eq {y : (X.obj (op K)) _⦋0⦌} {i : Fin n}
    (hy : HasDegenerateEnds X i.castSucc.castSucc y) (f : I' ⟶ I) (hf : I' i = ⦋0⦌) :
    ∃ V : Diagram (NDelta.over I') B, (pointDiagram j (shapeIso γ δ).hom y).comap
      (shapeMap f ▷ Δ[1]) = (Chains.constDiagram (chainLength K) V).comap (fst _ _) := by
  obtain ⟨K', w, γ', hw, h₁, h₂⟩ := exists_algebraIndex_map γ f
  obtain ⟨K₀, g, x, hK₀, hx⟩ := hy w ((SimplexCategory.skeletal ⟨Pi.isoApp γ' i⟩).symm.trans hf)
  have hs : 𝟙 _ ≫ chainDomainMap.{max v w w'} w =
      (chainDomainMap w ≫ (shapeIso γ δ).inv) ≫ (shapeIso γ δ).hom := by simp
  have hg : 𝟙 _ ≫ chainDomainMap.{max v w w'} g = chainDomainMap g ≫ 𝟙 _ := by simp
  obtain ⟨N, hN⟩ : ∃ N : Diagram (chainDomain n 1 K₀) B, (pointDiagram j (shapeIso γ δ).hom y).comap
      (chainDomainMap w ≫ (shapeIso γ δ).inv) =
        (Chains.constDiagram (chainLength K) N).comap (chainDomainMap g) :=
    ⟨_, eq_constDiagram_of_reindex h₂ (hK₀ (Fin.last (n + 1)) (Fin.castSucc_lt_last _))
      ((pointDiagram_map j hs y).symm.trans ((congrArg (pointDiagram j (𝟙 _)) hx).trans
        (pointDiagram_map j hg x)))⟩
  obtain ⟨h, hh⟩ := exists_tensorHom_map_eq.{max v w w'}
    (hK₀ (Fin.last n).castSucc (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last i)))
      ((NDelta.overFunctor n).map ((initFunctor n).map ((takeFunctor (n + 1) 1).map g)))
        ((takeFunctor (n + 1) 1).map g (Fin.last n))
  rw [chainDomainMap_comp_inv_eq] at hN
  refine ⟨(N.comap h).comap (shapeMap γ'.hom), comap_comp_eq ?_
    (comap_eq_of_whiskerLeft (IsIso.comp_isIso' h₁ δ.isIso_inv)
      (V := Chains.constDiagram (chainLength K) (N.comap h))
        (hN.trans (congrArg
          (fun φ => Diagram.comap φ (Chains.constDiagram (chainLength K) N)) hh)))⟩
  exact (congrArg shapeMap hw).symm.trans ((NDelta.overFunctor n).map_comp _ _)

/-- The diagram of a chain of maps with degenerate ends is a constant chain at the ends of the
maps. -/
theorem exists_comap_inclAt_eq {y : (X.obj (op K)) _⦋0⦌}
    (hy : HasDegenerateEnds X (Fin.last n).castSucc y) (p : Fin 2) :
    ∃ V : Diagram (NDelta.over I) B, (pointDiagram j (shapeIso γ δ).hom y).comap
      (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p)) = Chains.constDiagram (chainLength K) V := by
  obtain ⟨K', w, e, he, hw⟩ := exists_map_of_entry K (Fin.last n).castSucc
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ p ≫ δ.hom)
  obtain ⟨K₀, g, x, hK₀, hx⟩ := hy w (SimplexCategory.skeletal ⟨e⟩).symm
  have hw₁ : IsIso ((initFunctor n).map ((takeFunctor (n + 1) 1).map w)) :=
    (isIso_pi_iff _).2 fun a => hw _ fun h =>
      (Fin.castSucc_lt_last a).ne (Fin.castSucc_injective _ h)
  have hw₂ : IsIso ((dropFunctor (n + 1) 1).map w 0) := hw _ fun h =>
    ((Nat.lt_succ_self n).trans_le (Nat.le_add_right _ _)).ne' (congrArg Fin.val h)
  obtain ⟨s, hs⟩ : ∃ s : NDelta.over.{max v w w'} I ⟶ chainDomain n 1 K', s ≫ chainDomainMap w =
      inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p) ≫ (shapeIso γ δ).hom := by
    have hv : (SSet.stdSimplex.{max v w w'}.map δ.hom).app _ (SSet.stdSimplex.obj₀Equiv.symm p) =
        (SSet.stdSimplex.map ((takeFunctor (n + 1) 1).map w (Fin.last n))).app _
          (SSet.stdSimplex.objEquiv.symm e.hom) := congrArg SSet.stdSimplex.objEquiv.symm he.symm
    refine ⟨shapeMap (γ.hom ≫ inv ((initFunctor n).map ((takeFunctor (n + 1) 1).map w))) ≫
      inclAt _ (SSet.stdSimplex.objEquiv.symm e.hom), ?_⟩
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (inclAt_comp_tensorHom _ _ _))).trans
      (Eq.trans ?_ (inclAt_comp_tensorHom _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans (congrArg₂ (fun f v => f ≫ inclAt _ v) ?_ hv.symm)
    refine ((NDelta.overFunctor n).map_comp _ _).symm.trans ?_
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rfl
  obtain ⟨N, hN⟩ : ∃ N : Diagram (chainDomain n 1 K₀) B, (pointDiagram j (shapeIso γ δ).hom y).comap
      (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p)) =
        (Chains.constDiagram (chainLength K) N).comap (s ≫ chainDomainMap g) :=
    ⟨_, eq_constDiagram_of_reindex hw₂ (hK₀ (Fin.last (n + 1)) (Fin.castSucc_lt_last _))
      ((pointDiagram_map j hs y).symm.trans ((congrArg (pointDiagram j s) hx).trans
        (pointDiagram_map j (s := s ≫ chainDomainMap g) (e := 𝟙 _) (by simp) x)))⟩
  exact ⟨N.comap _, hN⟩

variable {K₀ : Fin (n + 1 + 1) → SimplexCategory} {I₀ : Fin n → SimplexCategory}
  {b b₀ : SimplexCategory}

omit j in
/-- The maps of shapes of compatible maps of multi-indices. -/
theorem shapeMap_comp_eq {γ : I ≅ algebraIndex K} {δ : b ≅ mapLength K} {γ₀ : I₀ ≅ algebraIndex K₀}
    {δ₀ : b₀ ≅ mapLength K₀} {u : K₀ ⟶ K} {f : I₀ ⟶ I} {g : b₀ ⟶ b}
    (hf : f ≫ γ.hom = γ₀.hom ≫ (initFunctor n).map ((takeFunctor (n + 1) 1).map u))
    (hg : g ≫ δ.hom = δ₀.hom ≫ (takeFunctor (n + 1) 1).map u (Fin.last n)) :
    (shapeIso.{u} γ₀ δ₀).hom ≫ chainDomainMap u =
      (shapeMap f ⊗ₘ SSet.stdSimplex.map g) ≫ (shapeIso γ δ).hom := by
  refine (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans (Eq.trans ?_
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm)
  refine congrArg₂ (· ⊗ₘ ·) ?_ ?_
  · exact ((NDelta.overFunctor n).map_comp _ _).symm.trans ((congrArg (NDelta.overFunctor n).map
      hf.symm).trans ((NDelta.overFunctor n).map_comp _ _))
  · exact (SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg SSet.stdSimplex.map
      hg.symm).trans (SSet.stdSimplex.map_comp _ _))

/-- The diagrams of chains of maps are natural in the multi-index. -/
theorem mapDiagram_map {γ : I ≅ algebraIndex K} {δ : b ≅ mapLength K} {γ₀ : I₀ ≅ algebraIndex K₀}
    {δ₀ : b₀ ≅ mapLength K₀} (hK : chainLength K = ⦋0⦌) {u : K₀ ⟶ K} {f : I₀ ⟶ I} {g : b₀ ⟶ b}
    (hf : f ≫ γ.hom = γ₀.hom ≫ (initFunctor n).map ((takeFunctor (n + 1) 1).map u))
    (hg : g ≫ δ.hom = δ₀.hom ≫ (takeFunctor (n + 1) 1).map u (Fin.last n))
    (y : (X.obj (op K)) _⦋0⦌) : mapDiagram j γ₀ δ₀ ((X.map u.op).app _ y) =
      (mapDiagram j γ δ y).comap (shapeMap f ⊗ₘ SSet.stdSimplex.map g) :=
  eval_pointDiagram_map_eq j γ δ y hK (shapeMap_comp_eq hf hg) 0

variable {H : SSet.{max v w w'}} {m : H ⟶ X.obj (op K)} (hm : IsCellInclusion X m)

include hm

/-- A map between two algebras with fixed ends is a transformation between their diagrams that is an
identity over the sides. -/
theorem exists_curry_mapDiagram_eq (z : H _⦋0⦌)
    {M : Diagram (NDelta.over.{max v w w'} I ⊗ Δ[1]) B} (hM : mapDiagram j γ δ (m.app _ z) = M)
    {A A' : Diagrams (NDelta.over.{max v w w'} I) B} (hA : M.comap ι₀ = A.as)
    (hA' : M.comap ι₁ = A'.as) : ∃ σ : A ⟶ A', curry M = arrowDiagram σ ∧ ∀ i, I i ≠ ⦋0⦌ →
      ∀ ⦃I' : Fin n → SimplexCategory⦄ (f : I' ⟶ I), IsSide i f →
        ∃ h, restrictMap (shapeMap f) σ = eqToHom h := by
  obtain ⟨σ, hσ⟩ := exists_arrowDiagram_eq (W := curry M) (x := A) (y := A')
    (congrArg Diagrams.mk ((comap_ι₀_eq M).symm.trans hA))
    (congrArg Diagrams.mk ((comap_ι₁_eq M).symm.trans hA'))
  refine ⟨σ, hσ, fun i hi I' f hf => ?_⟩
  obtain ⟨V, hV⟩ := exists_comap_pointDiagram_eq j γ δ (hm.hasDegenerateEnds i.castSucc.castSucc
    (fun h => hi ((SimplexCategory.skeletal ⟨Pi.isoApp γ i⟩).trans h)) z) f hf.1
  have hV' := comap_eval_eq hV
  exact exists_restrictMap_eq_of_comap hσ ((congrArg (Diagram.comap _) hM).symm.trans hV')

end Sides

end PrTensor.AlgebraPoints
