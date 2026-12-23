import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.CobordismLurie.AnyUniverse.Proofs.Descent.Products
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.PrTensor.Presentation.Proofs.Invertible.Spaces

/-!
# Adjoints in products

A 1-morphism of a product of bisimplicial spaces with Kan levels has a left and a right adjoint as
soon as its components have.

## Main result

* `HigherCat.Bridge.HasAdjointCells.pi`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open CobordismLurie.AnyUniverse (piSpace piSpaceIso)

noncomputable section

namespace HigherCat

variable {ι : Type}

/-! ### Products of simplicial sets -/

section Levels

variable {A B : SSet.{u}} {K L : ι → SSet.{u}} (a : ∀ i, A ⟶ K i) (b : ∀ i, B ⟶ L i)

/-- A product of two products is the product of the products. -/
theorem isIso_pi_lift_tensorHom [IsIso (Pi.lift a)] [IsIso (Pi.lift b)] :
    IsIso (Pi.lift fun i => a i ⊗ₘ b i) := by
  refine ⟨lift (Limits.Pi.map (fun i => fst (K i) (L i)) ≫ inv (Pi.lift a))
    (Limits.Pi.map (fun i => snd (K i) (L i)) ≫ inv (Pi.lift b)), ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.id_comp, ← Category.assoc, IsIso.comp_inv_eq]
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
    · rw [Category.assoc, lift_snd, Category.id_comp, ← Category.assoc, IsIso.comp_inv_eq]
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
  · refine Limits.Pi.hom_ext _ _ fun i => ?_
    have ha : inv (Pi.lift a) ≫ a i = Pi.π K i := by rw [IsIso.inv_comp_eq, Pi.lift_π]
    have hb : inv (Pi.lift b) ≫ b i = Pi.π L i := by rw [IsIso.inv_comp_eq, Pi.lift_π]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [ha, hb]

variable (ha : IsWeakEquivalence (Pi.lift a))

include ha

/-- Every family of components is that of a vertex. -/
theorem exists_π₀_mk_eq (c : ∀ i, SSet.π₀ (K i)) :
    ∃ x : A _⦋0⦌, ∀ i, SSet.π₀.mk ((a i).app (op ⦋0⦌) x) = c i := by
  choose k hk using fun i => SSet.π₀.mk_surjective (c i)
  let q : (∏ᶜ K) _⦋0⦌ := (piSpaceIso K).hom.app (op ⦋0⦌) k
  have hq : ∀ i, (Pi.π K i).app (op ⦋0⦌) q = k i := fun i =>
    congrArg (fun g : piSpace K ⟶ K i => g.app (op ⦋0⦌) k)
      (Pi.lift_π (CobordismLurie.AnyUniverse.piSpace.proj K) i)
  obtain ⟨c', hc'⟩ := ha.bijective_mapπ₀.2 (SSet.π₀.mk q)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c'
  refine ⟨x, fun i => ?_⟩
  have e := congrArg (SSet.mapπ₀ (Pi.π K i)) hc'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, hq, hk] at e
  rw [← e]
  exact congrArg (fun g : A ⟶ K i => SSet.π₀.mk (g.app (op ⦋0⦌) x)) (Pi.lift_π a i).symm

/-- Path components are determined by their images. -/
theorem eq_of_mapπ₀_eq [∀ i, SSet.KanComplex (K i)] {c c' : SSet.π₀ A}
    (h : ∀ i, SSet.mapπ₀ (a i) c = SSet.mapπ₀ (a i) c') : c = c' := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective c'
  refine ha.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine BraidedDualizability.Invertible.π₀_mk_pi_eq K fun i => ?_
  have e := h i
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  have key : ∀ z : A _⦋0⦌, (Pi.π K i).app (op ⦋0⦌) ((Pi.lift a).app (op ⦋0⦌) z) =
      (a i).app (op ⦋0⦌) z := fun z =>
    congrArg (fun g : A ⟶ K i => g.app (op ⦋0⦌) z) (Pi.lift_π a i)
  rw [key, key, e]

end Levels

/-! ### Products of simplicial spaces -/

/-- The product of a family of diagrams of simplicial sets, formed in each degree. -/
def piDiagram {J : Type} [SmallCategory J] (X : ι → J ⥤ SSet.{u}) : J ⥤ SSet.{u} where
  obj a := piSpace fun i => (X i).obj a
  map f :=
    { app := fun n => ↾fun x i => ((X i).map f).app n (x i)
      naturality := fun _ _ g => ConcreteCategory.hom_ext _ _ fun x =>
        funext fun i => NatTrans.naturality_apply ((X i).map f) g (x i) }
  map_id a := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    congrArg (fun g => g.app n (x i)) ((X i).map_id a))
  map_comp f g := NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
    funext fun i => congrArg (fun g => g.app n (x i)) ((X i).map_comp f g))

/-- Its projections. -/
def piDiagram.proj {J : Type} [SmallCategory J] (X : ι → J ⥤ SSet.{u}) (i : ι) :
    piDiagram X ⟶ X i where
  app a := CobordismLurie.AnyUniverse.piSpace.proj (fun i => (X i).obj a) i
  naturality _ _ _ := rfl

section Arrows

variable {X : ι → SimplicialObject SSet.{u}}

/-- The product of simplicial spaces is the product in each degree. -/
instance (a : SimplexCategoryᵒᵖ) : IsIso (Pi.lift fun i => (piDiagram.proj X i).app a) :=
  (piSpaceIso fun i => (X i).obj a).isIso_hom

/-- Products of points are points. -/
instance : IsIso (Pi.lift fun _ : ι => 𝟙 (Δ[0] : SSet.{u})) := by
  rw [(isTerminalPi _ fun _ => SSet.stdSimplex.isTerminalObj₀).hom_ext (Pi.lift _)
    (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
      (isTerminalPi (fun _ => Δ[0]) fun _ => SSet.stdSimplex.isTerminalObj₀)).hom]
  infer_instance

variable (hX : ∀ i a, SSet.KanComplex ((X i).obj a))

include hX

/-- Products of Kan complexes are Kan complexes. -/
theorem kanComplex_piDiagram (a : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((piDiagram X).obj a) :=
  have := kanComplex_pi fun i => (X i).obj a
  show SSet.KanComplex (piSpace fun i => (X i).obj a) from
    kanComplex_of_isIso (piSpaceIso fun i => (X i).obj a).hom

/-- Arrows of a product are families of arrows. -/
theorem isWeakEquivalence_pi_lift_mapSpace (x y : ((piDiagram X) _⦋0⦌) _⦋0⦌) :
    IsWeakEquivalence (Pi.lift fun i => mapSpace.map (piDiagram.proj X i) x y) := by
  have := kanComplex_piDiagram hX
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor ((piDiagram X) _⦋0⦌) ((piDiagram X) _⦋0⦌)
  have := fun i => kanComplex_tensor ((X i) _⦋0⦌) ((X i) _⦋0⦌)
  have := isIso_pi_lift_tensorHom (fun i => (piDiagram.proj X i).app (op ⦋0⦌))
    fun i => (piDiagram.proj X i).app (op ⦋0⦌)
  exact isWeakEquivalence_pi_lift_hoPullback_map _ _ _ _ _ (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _)

/-- Triangles of a product are families of triangles. -/
theorem isWeakEquivalence_pi_lift_compSpace (x y z : ((piDiagram X) _⦋0⦌) _⦋0⦌) :
    IsWeakEquivalence (Pi.lift fun i => compSpace.map (piDiagram.proj X i) x y z) := by
  have := kanComplex_piDiagram hX
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor ((piDiagram X) _⦋0⦌) ((piDiagram X) _⦋0⦌)
  have := kanComplex_tensor ((piDiagram X) _⦋0⦌) ((piDiagram X) _⦋0⦌ ⊗ (piDiagram X) _⦋0⦌)
  have := fun i => kanComplex_tensor ((X i) _⦋0⦌) ((X i) _⦋0⦌)
  have := fun i => kanComplex_tensor ((X i) _⦋0⦌) ((X i) _⦋0⦌ ⊗ (X i) _⦋0⦌)
  have := isIso_pi_lift_tensorHom (fun i => (piDiagram.proj X i).app (op ⦋0⦌))
    fun i => (piDiagram.proj X i).app (op ⦋0⦌)
  have := isIso_pi_lift_tensorHom (fun i => (piDiagram.proj X i).app (op ⦋0⦌))
    fun i => (piDiagram.proj X i).app (op ⦋0⦌) ⊗ₘ (piDiagram.proj X i).app (op ⦋0⦌)
  exact isWeakEquivalence_pi_lift_hoPullback_map _ _ _ _ _ (isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _)

/-- The spaces of arrows between the components are Kan complexes. -/
theorem kanComplex_mapSpace_component (x y : ((piDiagram X) _⦋0⦌) _⦋0⦌) (i : ι) :
    SSet.KanComplex (mapSpace (X i) (((piDiagram.proj X i).app (op ⦋0⦌)).app (op ⦋0⦌) x)
      (((piDiagram.proj X i).app (op ⦋0⦌)).app (op ⦋0⦌) y)) := by
  have := hX i
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor ((X i) _⦋0⦌) ((X i) _⦋0⦌)
  exact kanComplex_hoPullback _ _

/-- An arrow of a product is determined by its components. -/
theorem HoArrow.ext_piDiagram {u v : HoArrow (piDiagram X)}
    (h : ∀ i, u.map (piDiagram.proj X i) = v.map (piDiagram.proj X i)) : u = v := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨x', y', c'⟩ := v
  obtain rfl : x = x' := funext fun i => congrArg HoArrow.src (h i)
  obtain rfl : y = y' := funext fun i => congrArg HoArrow.tgt (h i)
  have := kanComplex_mapSpace_component hX x y
  obtain rfl : c = c' := eq_of_mapπ₀_eq _ (isWeakEquivalence_pi_lift_mapSpace hX x y) fun i =>
    eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (h i)).2)).2
  rfl

/-- Every family of arrows is that of the components of an arrow. -/
theorem HoArrow.exists_piDiagram (a : ∀ i, HoArrow (X i)) :
    ∃ u : HoArrow (piDiagram X), ∀ i, u.map (piDiagram.proj X i) = a i := by
  obtain ⟨p, hp⟩ := exists_π₀_mk_eq _ (isWeakEquivalence_pi_lift_mapSpace hX
    (fun i => (a i).src) fun i => (a i).tgt) fun i => (a i).2.2
  refine ⟨⟨_, _, SSet.π₀.mk p⟩, fun i => ?_⟩
  exact congrArg (fun c => (⟨(a i).src, (a i).tgt, c⟩ : HoArrow (X i)))
    ((SSet.mapπ₀_mk _ _).trans (hp i))

/-- Arrows of a product compose as soon as their components do. -/
theorem HoArrow.isComposite_piDiagram {u v w : HoArrow (piDiagram X)}
    (h : ∀ i, HoArrow.IsComposite (u.map (piDiagram.proj X i)) (v.map (piDiagram.proj X i))
      (w.map (piDiagram.proj X i))) : HoArrow.IsComposite u v w := by
  obtain ⟨x, y, a⟩ := u
  obtain ⟨y', z, b⟩ := v
  obtain ⟨x', z', c⟩ := w
  obtain rfl : y = y' := funext fun i => (h i).endpoints.1
  obtain rfl : x' = x := funext fun i => (h i).endpoints.2.1
  obtain rfl : z' = z := funext fun i => (h i).endpoints.2.2
  have key : ∀ i, ∃ t : (compSpace (X i) (x' i) (y i) (z' i)) _⦋0⦌,
      SSet.π₀.mk ((compSpace.first (X i) _ _ _).app (op ⦋0⦌) t) =
        SSet.mapπ₀ (mapSpace.map (piDiagram.proj X i) x' y) a ∧
      SSet.π₀.mk ((compSpace.second (X i) _ _ _).app (op ⦋0⦌) t) =
        SSet.mapπ₀ (mapSpace.map (piDiagram.proj X i) y z') b ∧
      SSet.π₀.mk ((compSpace.composite (X i) _ _ _).app (op ⦋0⦌) t) =
        SSet.mapπ₀ (mapSpace.map (piDiagram.proj X i) x' z') c := by
    intro i
    obtain ⟨x₁, y₁, z₁, a', b', c', ⟨t, ht₁, ht₂, ht₃⟩, e₁, e₂, e₃⟩ := h i
    obtain ⟨rfl, e₁⟩ := Sigma.mk.inj e₁
    obtain ⟨rfl, e₁⟩ := Sigma.mk.inj (eq_of_heq e₁)
    obtain ⟨-, e₂⟩ := Sigma.mk.inj e₂
    obtain ⟨rfl, e₂⟩ := Sigma.mk.inj (eq_of_heq e₂)
    obtain ⟨-, e₃⟩ := Sigma.mk.inj e₃
    obtain ⟨-, e₃⟩ := Sigma.mk.inj (eq_of_heq e₃)
    exact ⟨t, ht₁.trans (eq_of_heq e₁).symm, ht₂.trans (eq_of_heq e₂).symm,
      ht₃.trans (eq_of_heq e₃).symm⟩
  choose t h₁ h₂ h₃ using key
  obtain ⟨s, hs⟩ := exists_π₀_mk_eq _ (isWeakEquivalence_pi_lift_compSpace hX x' y z')
    fun i => SSet.π₀.mk (t i)
  have aux : ∀ (i : ι) {K : SSet.{u}} (f : compSpace (X i) (x' i) (y i) (z' i) ⟶ K),
      SSet.π₀.mk ((compSpace.map (piDiagram.proj X i) x' y z' ≫ f).app (op ⦋0⦌) s) =
        SSet.π₀.mk (f.app (op ⦋0⦌) (t i)) := fun i K f =>
    ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ f) (hs i))).trans (SSet.mapπ₀_mk _ _)
  refine ⟨x', y, z', a, b, c, ⟨s, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · have := kanComplex_mapSpace_component hX x' y
    exact eq_of_mapπ₀_eq _ (isWeakEquivalence_pi_lift_mapSpace hX x' y) fun i =>
      (SSet.mapπ₀_mk _ _).trans ((congrArg (fun g => SSet.π₀.mk (g.app (op ⦋0⦌) s))
        (compSpace.map_first (piDiagram.proj X i) x' y z')).symm.trans ((aux i _).trans (h₁ i)))
  · have := kanComplex_mapSpace_component hX y z'
    exact eq_of_mapπ₀_eq _ (isWeakEquivalence_pi_lift_mapSpace hX y z') fun i =>
      (SSet.mapπ₀_mk _ _).trans ((congrArg (fun g => SSet.π₀.mk (g.app (op ⦋0⦌) s))
        (compSpace.map_second (piDiagram.proj X i) x' y z')).symm.trans ((aux i _).trans (h₂ i)))
  · have := kanComplex_mapSpace_component hX x' z'
    exact eq_of_mapπ₀_eq _ (isWeakEquivalence_pi_lift_mapSpace hX x' z') fun i =>
      (SSet.mapπ₀_mk _ _).trans ((congrArg (fun g => SSet.π₀.mk (g.app (op ⦋0⦌) s))
        (compSpace.map_composite (piDiagram.proj X i) x' y z')).symm.trans ((aux i _).trans (h₃ i)))

end Arrows

/-! ### Products of bisimplicial spaces -/

section Cells

variable (Z : ι → SimplicialObject (SimplicialObject SSet.{u}))

/-- The product of a family of bisimplicial spaces. -/
def piBisimplicial : SimplicialObject (SimplicialObject SSet.{u}) where
  obj a := piDiagram fun i => (Z i).obj a
  map f :=
    { app := fun b =>
        { app := fun n => ↾fun x i => (((Z i).map f).app b).app n (x i)
          naturality := fun _ _ g => ConcreteCategory.hom_ext _ _ fun x =>
            funext fun i => NatTrans.naturality_apply (((Z i).map f).app b) g (x i) }
      naturality := fun _ _ g => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
        fun x => funext fun i => congrArg (fun t => t.app n (x i)) (((Z i).map f).naturality g)) }
  map_id a := NatTrans.ext (funext fun b => NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
      congrArg (fun t => (t.app b).app n (x i)) ((Z i).map_id a)))
  map_comp f g := NatTrans.ext (funext fun b => NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
      congrArg (fun t => (t.app b).app n (x i)) ((Z i).map_comp f g)))

/-- Its projections. -/
def piBisimplicial.proj (i : ι) : piBisimplicial Z ⟶ Z i where
  app a := piDiagram.proj (fun i => (Z i).obj a) i
  naturality _ _ _ := rfl

variable {Z} (hZ : ∀ i a b, SSet.KanComplex (((Z i).obj a).obj b))

include hZ

/-- A simplex of a product presents an adjunction as soon as its components do. -/
theorem UnitCounitCell.pi {ω : (((piBisimplicial Z) _⦋4⦌) _⦋0⦌) _⦋0⦌}
    (h : ∀ i, UnitCounitCell (Z i) (ω i)) : UnitCounitCell (piBisimplicial Z) ω := by
  have hop : ∀ {n k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (u : HoArrow ((piBisimplicial Z) _⦋n⦌))
      {i : ι} {a : HoArrow ((Z i) _⦋n⦌)}, u.map (piDiagram.proj _ i) = a →
      (u.map ((piBisimplicial Z).map θ.op)).map (piDiagram.proj _ i) =
        a.map ((Z i).map θ.op) := fun θ u i a e =>
    (HoArrow.map_map_op (piBisimplicial.proj Z i) θ u).symm.trans (congrArg _ e)
  have hid : ∀ {n : ℕ} (x : (((piBisimplicial Z) _⦋n⦌) _⦋0⦌) _⦋0⦌) (i : ι),
      (HoArrow.id x).map (piDiagram.proj (fun i => (Z i) _⦋n⦌) i) = HoArrow.id (x i) :=
    fun x i => HoArrow.map_id_arrow _ _
  have hex : ∀ {n : ℕ} (a : ∀ i, HoArrow ((Z i) _⦋n⦌)), ∃ u : HoArrow ((piBisimplicial Z) _⦋n⦌),
      ∀ i, u.map (piDiagram.proj _ i) = a i := fun {n} a =>
    HoArrow.exists_piDiagram (fun i => hZ i (op ⦋n⦌)) a
  have hext : ∀ {n : ℕ} {u v : HoArrow ((piBisimplicial Z) _⦋n⦌)},
      (∀ i, u.map (piDiagram.proj _ i) = v.map (piDiagram.proj _ i)) → u = v :=
    fun {n} _ _ => HoArrow.ext_piDiagram fun i => hZ i (op ⦋n⦌)
  have hcomp : ∀ {n : ℕ} {u v w : HoArrow ((piBisimplicial Z) _⦋n⦌)},
      (∀ i, HoArrow.IsComposite (u.map (piDiagram.proj _ i)) (v.map (piDiagram.proj _ i))
        (w.map (piDiagram.proj _ i))) → HoArrow.IsComposite u v w :=
    fun {n} _ _ _ => HoArrow.isComposite_piDiagram fun i => hZ i (op ⦋n⦌)
  have congr : ∀ {n : ℕ} {u v w : HoArrow ((piBisimplicial Z) _⦋n⦌)} {i : ι}
      {a b c : HoArrow ((Z i) _⦋n⦌)}, u.map (piDiagram.proj _ i) = a →
      v.map (piDiagram.proj _ i) = b → w.map (piDiagram.proj _ i) = c →
      HoArrow.IsComposite a b c → HoArrow.IsComposite (u.map (piDiagram.proj _ i))
        (v.map (piDiagram.proj _ i)) (w.map (piDiagram.proj _ i)) := by
    rintro n u v w i _ _ _ rfl rfl rfl h
    exact h
  choose T T' η ε η' ε' lη εl ηr rε h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ A B C D z y using h
  choose A a₁ a₂ a₃ a₄ a₅ using A
  choose B b₁ b₂ b₃ b₄ b₅ using B
  choose C c₁ c₂ c₃ c₄ c₅ using C
  choose D d₁ d₂ d₃ d₄ d₅ using D
  choose z z₁ z₂ using z
  choose y y₁ y₂ using y
  obtain ⟨t, ht⟩ := hex T
  obtain ⟨t', ht'⟩ := hex T'
  obtain ⟨n, hn⟩ := hex η
  obtain ⟨e, he⟩ := hex ε
  obtain ⟨n', hn'⟩ := hex η'
  obtain ⟨e', he'⟩ := hex ε'
  obtain ⟨ln, hln⟩ := hex lη
  obtain ⟨el, hel⟩ := hex εl
  obtain ⟨nr, hnr⟩ := hex ηr
  obtain ⟨re, hre⟩ := hex rε
  obtain ⟨a, ha⟩ := hex A
  obtain ⟨b, hb⟩ := hex B
  obtain ⟨c, hc⟩ := hex C
  obtain ⟨d, hd⟩ := hex D
  obtain ⟨p, hp⟩ := hex z
  obtain ⟨q, hq⟩ := hex y
  refine ⟨t, t', n, e, n', e', ln, el, nr, re,
    funext fun i => (congrArg HoArrow.src (ht i)).trans (h₁ i),
    funext fun i => (congrArg HoArrow.tgt (ht i)).trans (h₂ i),
    hcomp fun i => ?_, hcomp fun i => ?_,
    funext fun i => (congrArg HoArrow.src (hn i)).trans (h₅ i),
    funext fun i => (congrArg HoArrow.tgt (hn i)).trans (h₆ i),
    funext fun i => (congrArg HoArrow.src (he i)).trans (h₇ i),
    funext fun i => (congrArg HoArrow.tgt (he i)).trans (h₈ i),
    hcomp fun i => ?_, hcomp fun i => ?_,
    ⟨a, funext fun i => (congrArg HoArrow.src (ha i)).trans (a₁ i),
      funext fun i => (congrArg HoArrow.tgt (ha i)).trans (a₂ i),
      hext fun i => ((hop _ a (ha i)).trans (a₃ i)).trans
        (hid (edgeOf (piBisimplicial Z) ω 0 1) i).symm,
      hext fun i => ((hop _ a (ha i)).trans (a₄ i)).trans (hn i).symm,
      hext fun i => ((hop _ a (ha i)).trans (a₅ i)).trans (hnr i).symm⟩,
    ⟨b, funext fun i => (congrArg HoArrow.src (hb i)).trans (b₁ i),
      funext fun i => (congrArg HoArrow.tgt (hb i)).trans (b₂ i),
      hext fun i => ((hop _ b (hb i)).trans (b₃ i)).trans (he i).symm,
      hext fun i => ((hop _ b (hb i)).trans (b₄ i)).trans
        (hid (edgeOf (piBisimplicial Z) ω 2 3) i).symm,
      hext fun i => ((hop _ b (hb i)).trans (b₅ i)).trans (hre i).symm⟩,
    ⟨c, funext fun i => (congrArg HoArrow.src (hc i)).trans (c₁ i),
      funext fun i => (congrArg HoArrow.tgt (hc i)).trans (c₂ i),
      hext fun i => ((hop _ c (hc i)).trans (c₃ i)).trans (hn' i).symm,
      hext fun i => ((hop _ c (hc i)).trans (c₄ i)).trans
        (hid (edgeOf (piBisimplicial Z) ω 3 4) i).symm,
      hext fun i => ((hop _ c (hc i)).trans (c₅ i)).trans (hln i).symm⟩,
    ⟨d, funext fun i => (congrArg HoArrow.src (hd i)).trans (d₁ i),
      funext fun i => (congrArg HoArrow.tgt (hd i)).trans (d₂ i),
      hext fun i => ((hop _ d (hd i)).trans (d₃ i)).trans
        (hid (edgeOf (piBisimplicial Z) ω 1 2) i).symm,
      hext fun i => ((hop _ d (hd i)).trans (d₄ i)).trans (he' i).symm,
      hext fun i => ((hop _ d (hd i)).trans (d₅ i)).trans (hel i).symm⟩,
    ⟨p, hcomp fun i => ?_, hcomp fun i => ?_⟩, q, hcomp fun i => ?_, hcomp fun i => ?_⟩
  · exact congr (ht i) (ht' i)
      ((hid _ i).trans (congrArg HoArrow.id (congrArg HoArrow.src (ht i)))) (h₃ i)
  · exact congr (ht' i) (ht i)
      ((hid _ i).trans (congrArg HoArrow.id (congrArg HoArrow.tgt (ht i)))) (h₄ i)
  · exact congr (hop _ _ (hop _ _ (hop _ _ (ht' i)))) (hn i) (hn' i) (h₉ i)
  · exact congr (hop _ _ (ht' i)) (he i) (he' i) (h₁₀ i)
  · exact congr (hln i) (hel i) (hp i) (z₁ i)
  · exact congr (hop _ _ (ht i)) (hp i) (hid _ i) (z₂ i)
  · exact congr (hnr i) (hre i) (hq i) (y₁ i)
  · exact congr (hq i) (hop _ _ (ht' i)) (hid _ i) (y₂ i)

/-- The same for paths between points. -/
theorem π₀_mk_eq_piBisimplicial {a b : SimplexCategoryᵒᵖ}
    {x y : (((piBisimplicial Z).obj a).obj b) _⦋0⦌}
    (h : ∀ i, SSet.π₀.mk (x i) = SSet.π₀.mk (y i)) : SSet.π₀.mk x = SSet.π₀.mk y :=
  have := fun i => hZ i a b
  eq_of_mapπ₀_eq (fun i => (piDiagram.proj (fun i => (Z i).obj a) i).app b)
    (isWeakEquivalence_of_isIso _) fun i => (SSet.mapπ₀_mk _ _).trans ((h i).trans
      (SSet.mapπ₀_mk ((piDiagram.proj (fun i => (Z i).obj a) i).app b) y).symm)

namespace Bridge

/-- A family of 1-morphisms with adjoints has adjoints in the product. -/
theorem hasAdjointCells_piBisimplicial {f : (((piBisimplicial Z) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : ∀ i, HasAdjointCells (Z i) (f i)) : HasAdjointCells (piBisimplicial Z) f := by
  choose ω hω e using fun i => (h i).1
  choose ω' hω' e' using fun i => (h i).2
  exact ⟨⟨ω, UnitCounitCell.pi hZ hω, π₀_mk_eq_piBisimplicial hZ e⟩,
    ω', UnitCounitCell.pi hZ hω', π₀_mk_eq_piBisimplicial hZ e'⟩

/-- **Adjoints in products.** If a bisimplicial space is levelwise equivalent to a product, a
1-morphism of it has adjoints as soon as its components have. -/
theorem HasAdjointCells.pi {Y : SimplicialObject (SimplicialObject SSet.{u})} (α : ∀ i, Y ⟶ Z i)
    (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hα : ∀ a b, IsWeakEquivalence (Pi.lift fun i => ((α i).app a).app b))
    {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : ∀ i, HasAdjointCells (Z i) ((((α i).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)) :
    HasAdjointCells Y f := by
  let φ : Y ⟶ piBisimplicial Z :=
    { app := fun a =>
        { app := fun b =>
            { app := fun n => ↾fun y i => (((α i).app a).app b).app n y
              naturality := fun _ _ g => ConcreteCategory.hom_ext _ _ fun y =>
                funext fun i => NatTrans.naturality_apply (((α i).app a).app b) g y }
          naturality := fun _ _ g => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
            fun y => funext fun i => congrArg (fun t => t.app n y) (((α i).app a).naturality g)) }
      naturality := fun _ _ g => NatTrans.ext (funext fun b => NatTrans.ext (funext fun n =>
        ConcreteCategory.hom_ext _ _ fun y => funext fun i =>
          congrArg (fun t => (t.app b).app n y) ((α i).naturality g))) }
  refine HasAdjointCells.of_map φ hY (fun a => kanComplex_piDiagram fun i => hZ i a)
    (fun a b => ?_) (hasAdjointCells_piBisimplicial hZ h)
  let g : (Y.obj a).obj b ⟶ piSpace fun i => ((Z i).obj a).obj b := (φ.app a).app b
  have e : g ≫ (piSpaceIso _).hom = Pi.lift fun i => ((α i).app a).app b :=
    Limits.Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π]
      exact congrArg (g ≫ ·) (Pi.lift_π _ i)
  exact IsWeakEquivalence.of_comp_right (f := g) (isWeakEquivalence_of_isIso _) (e ▸ hα a b)

end Bridge

end Cells

end HigherCat
