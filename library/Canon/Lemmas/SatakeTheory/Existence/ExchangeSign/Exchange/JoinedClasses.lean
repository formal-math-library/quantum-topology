import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ConstantClasses
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.MarkedTests
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.SignDiagram
import Mathlib.RingTheory.DualNumber

/-!
# Automorphisms joined to the identity keep classes

The classes of sheaves at test points over an algebra only depend on the object over its reduction.
So an automorphism of an object over a localisation of the line moves classes in a way that does not
change with the parameter: its value at one place keeps all classes if that at another is the
identity.

## Main results

* `SatakeTheory.IsClassAt.movesTo_of_line`: automorphisms of test points;
* `SatakeTheory.IsJoinedToId.moves`: automorphisms of chains.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry ClassicalLanglands InfinityCat
  DerivedGeometry LanglandsStatement LanglandsTheory LanglandsSpectral

namespace SatakeTheory

section Path

variable {k : Type u} [CommRing k] [Algebra ℚ k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {S : O} {a : Fin (π.obj S).card} {T : Type (u + 1)} [Category.{u} T]
  {o : T ⥤ Operation π} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest o) ⟶ W} {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)} {A : SheafHo ω β}

/-- Classes move in one way along both sides of a square. -/
theorem MovesTo.of_square {x y y' z : T} {u : x ⟶ y} {v : y ⟶ z} {u' : x ⟶ y'} {v' : y' ⟶ z}
    (e : u ≫ v = u' ≫ v') {g : o.obj x ⟶ operationAt (𝟙 S) a} {g₁ : o.obj y ⟶ operationAt (𝟙 S) a}
    {g₁' : o.obj y' ⟶ operationAt (𝟙 S) a} {g₂ : o.obj z ⟶ operationAt (𝟙 S) a}
    {w : o.map u ≫ g₁ = g} {w' : o.map u' ≫ g₁' = g} {v₁ : o.map v' ≫ g₂ = g₁'}
    {ξ η η' θ : ClassTuple k} (h : MovesTo hG A u w ξ η) (h' : MovesTo hG A u' w' ξ η')
    (h₁ : MovesTo hG A v' v₁ η' θ) (wv : o.map v ≫ g₂ = g₁) : MovesTo hG A v wv η θ :=
  h.of_comp (h'.comp h₁ (by rw [o.map_comp, Category.assoc, v₁, w'])) e wv

variable {F : T ⥤ CommAlgCat.{u} k}
  (hF : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ nerveMap F ≫ resolvedPoints k)

include hF in
/-- Let `h` be an automorphism of a test point that moves constant classes to constant ones, as two
maps `a₀` and `a₁` show.  Then its value `m` at one place keeps all classes if that at another is
the identity. -/
theorem IsClassAt.movesTo_of_path {z z' z'' : T} {b : z ⟶ z'} {e₀ e₁ : z' ⟶ z} {h : z' ⟶ z'}
    {a₀ a₁ : z' ⟶ z''} {h' : z'' ⟶ z''} {m : z ⟶ z} (hb₀ : b ≫ e₀ = 𝟙 z) (hb₁ : b ≫ e₁ = 𝟙 z)
    (ha : b ≫ a₀ = b ≫ a₁) (h₀ : a₀ ≫ h' = h ≫ a₀) (h₁ : a₁ ≫ h' = h ≫ a₁) (he₀ : h ≫ e₀ = e₀)
    (he₁ : h ≫ e₁ = e₁ ≫ m) (hz : IsField (F.obj z))
    (hb : ∀ s, (F.map a₀).hom s = (F.map a₁).hom s → ∃ r, (F.map b).hom r = s)
    {g : o.obj z ⟶ operationAt (𝟙 S) a} {g' : o.obj z' ⟶ operationAt (𝟙 S) a}
    {g'' : o.obj z'' ⟶ operationAt (𝟙 S) a} (w₀ : o.map e₀ ≫ g = g') (w₁ : o.map e₁ ≫ g = g')
    (w : o.map h ≫ g' = g') (v₀ : o.map a₀ ≫ g'' = g') (v₁ : o.map a₁ ≫ g'' = g')
    (v : o.map h' ≫ g'' = g'') (wm : o.map m ≫ g = g) {ξ : ClassTuple k}
    (hξ : IsClassAt hG A g ξ) : MovesTo hG A m wm ξ ξ := by
  have wb : o.map b ≫ g' = g := by
    rw [← w₀, ← Category.assoc, ← o.map_comp, hb₀, o.map_id, Category.id_comp]
  have hid := hξ.movesTo_id (o.map_id_comp g)
  obtain ⟨η, hη⟩ := hξ.exists_movesTo b wb
  obtain ⟨η', hη'⟩ := hη.target.exists_movesTo h w
  obtain ⟨θ, hθ⟩ := hη.target.exists_movesTo a₀ v₀
  obtain ⟨θ', hθ'⟩ := hθ.target.exists_movesTo h' v
  obtain ⟨ζ, hζ⟩ := hξ.exists_movesTo m wm
  -- the moved class is constant
  obtain ⟨ξ', hξ'⟩ := exists_movesTo_of_eq hF ha hz hb wb (hη'.of_square h₀.symm hθ hθ' v₀)
    (hη'.of_square h₁.symm (hη.of_square ha.symm hη hθ v₁) hθ' v₁)
  obtain rfl : ξ' = ξ := (hξ'.of_comp (hξ'.source.movesTo_id (o.map_id_comp g)) hb₀ w₀).unique
    (hη'.of_comp (hη.of_comp hid hb₀ w₀) he₀ w₀)
  rwa [(hη'.of_square he₁ (hη.of_comp hid hb₁ w₁) hζ w₁).unique (hξ'.of_comp hid hb₁ w₁)] at hζ

end Path

section Line

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {S : O} {a : Fin (π.obj S).card} {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ Operation π} {L : C ⥤ CommAlgCat.{u} k} {Q : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (hQ : ∀ {R R' : CommAlgCat.{u} k} {f g : R ⟶ R'}, (∀ x, IsNilpotent (f.hom x - g.hom x)) →
    Q.map f = Q.map g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (Comma.fst L Q ⋙ p)) ⟶ W}
  {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)}
  (hα : G ≫ β = nerveMap (Comma.fst (Comma.fst L Q ⋙ p) (𝟭 _)) ≫ nerveMap (Comma.snd L Q) ≫
    resolvedPoints k)
  {A : SheafHo ω β}

include hQ hα in
/-- **Automorphisms joined to the identity along a line keep classes** at test points over algebras
that only depend on reductions. -/
theorem IsClassAt.movesTo_of_line {z z' : Comma L Q} {K : Type u} [Field K] [Algebra k K]
    {f : Polynomial K} (hf : f ≠ 0) (eK : z.right ≅ CommAlgCat.of k K)
    (eP : z'.right ≅ CommAlgCat.of k (Localization.Away f)) {b : z ⟶ z'} {e : Fin 2 → (z' ⟶ z)}
    {h : z' ⟶ z'} {m : z ⟶ z} (hb : ∀ i, b ≫ e i = 𝟙 z)
    (hb' : ∀ i, p.map (e i).left ≫ p.map b.left = 𝟙 _)
    (hK : ∀ x, eP.hom.hom (b.right.hom (eK.inv.hom x)) =
      algebraMap (Polynomial K) _ (Polynomial.C x))
    (hh : h.right = 𝟙 _) (hh' : p.map h.left = 𝟙 _) (h₀ : h ≫ e 0 = e 0) (h₁ : h ≫ e 1 = e 1 ≫ m)
    {g : p.obj z.left ⟶ operationAt (𝟙 S) a} (w : p.map m.left ≫ g = g) {ξ : ClassTuple k}
    (hξ : IsClassAt hG A g ξ) : MovesTo hG A m w ξ ξ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨τ, hτ, hτc⟩ := exists_infinitesimalShift hf
  let B := Localization.Away f
  let B' := CommAlgCat.of k (DualNumber B)
  let a₀ : z'.right ⟶ B' := eP.hom ≫ CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k B B)
  let a₁ : z'.right ⟶ B' := eP.hom ≫ CommAlgCat.ofHom (τ.restrictScalars k)
  have ha : Q.map a₀ = Q.map a₁ :=
    hQ fun a => TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.2 (by
      rw [TrivSqZeroExt.fst_sub]
      exact (congrArg IsNilpotent (sub_eq_zero.2 (hτ (eP.hom.hom a)).symm)).mpr IsNilpotent.zero)
  -- the test point over the dual numbers, with its automorphism
  let z'' : Comma L Q := ⟨z'.left, B', z'.hom ≫ Q.map a₀⟩
  let α₀ : z' ⟶ z'' := ⟨𝟙 _, a₀, Functor.map_id_comp _ _⟩
  let α₁ : z' ⟶ z'' := ⟨𝟙 _, a₁, (Functor.map_id_comp _ _).trans (congrArg (z'.hom ≫ ·) ha)⟩
  have hw : L.map h.left ≫ z'.hom = z'.hom := by simp [hh]
  let h' : z'' ⟶ z'' := ⟨h.left, 𝟙 _, by simp [z'', reassoc_of% hw]⟩
  have hz (x : z.right) : eP.hom.hom (b.right.hom x) = algebraMap K B (eK.hom.hom x) := by
    have h := hK (eK.hom.hom x)
    rw [show eK.inv.hom (eK.hom.hom x) = x from ConcreteCategory.congr_hom eK.hom_inv_id x] at h
    exact h.trans (IsScalarTower.algebraMap_apply K (Polynomial K) B _).symm
  have hp : p.map b.left ≫ p.map (e 0).left = 𝟙 _ :=
    (p.map_comp _ _).symm.trans ((congrArg (fun g => p.map g.left) (hb 0)).trans (p.map_id _))
  have hop : p.map (e 1).left = p.map (e 0).left := by
    rw [← Category.comp_id (p.map (e 1).left), ← hp, ← Category.assoc, hb' 1, Category.id_comp]
  have hv {g : p.obj z'.left ⟶ operationAt (𝟙 S) a} : p.map h.left ≫ g = g := by
    rw [hh', Category.id_comp]
  have hc {a₂ : z'.right ⟶ B'} : a₂ ≫ 𝟙 B' = h.right ≫ a₂ := by
    rw [hh, Category.id_comp, Category.comp_id]
  refine hξ.movesTo_of_path (F := Comma.snd L Q) hα (a₀ := α₀) (a₁ := α₁) (h' := h')
    (g' := p.map (e 0).left ≫ g) (g'' := p.map (e 0).left ≫ g) (hb 0) (hb 1) ?_
    (CommaMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm) hc)
    (CommaMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm) hc) h₀ h₁
    ((CommAlgCat.algEquivOfIso eK).toMulEquiv.isField (Field.toIsField K)) (fun s hs => ?_) rfl
    (congrArg (· ≫ g) hop) hv (p.map_id_comp _) (p.map_id_comp _) hv w
  · refine CommaMorphism.ext rfl (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
    change TrivSqZeroExt.inl (eP.hom.hom (b.right.hom x)) = τ (eP.hom.hom (b.right.hom x))
    rw [hz, τ.commutes]
    rfl
  · obtain ⟨c, hc⟩ := hτc (eP.hom.hom s) hs.symm
    refine ⟨eK.inv.hom c, (CommAlgCat.algEquivOfIso eP).injective ((hz _).trans ?_)⟩
    rw [show eK.hom.hom (eK.inv.hom c) = c from ConcreteCategory.congr_hom eK.inv_hom_id c]
    exact hc

end Line

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : SSet.{u + 1}}
  {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) ⟶ W}
  {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)}
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))
  {A : SheafHo ω β} {S : FactorisationOperad.{u + 1}} {a : Fin S.index.card}
  {C : RootedChainPoint.{u, u + 1} k H X} {R : CommAlgCat.{u} k}
  {hC : (RootedChainPoint.toBase k H X).obj C = (operationAt (𝟙 S) a, R)}

include hα in
/-- **Automorphisms of chains that are joined to the identity** keep all classes of sheaves. -/
theorem IsJoinedToId.moves {m : C ⟶ C} (hm : IsJoinedToId m) {ξ : ClassTuple k}
    (hξ : IsClassAt hG A (ReducedTest.mark hC) ξ) : ReducedTest.Moves hG A m hC hC ξ ξ := by
  obtain ⟨K, _, _, f, P, eK, eP, b, e, h, hf, hb, hb', hK, hh', hh, h₀, h₁⟩ := hm
  let F := ReducedTest.ofObject (RootedChainPoint.toBase k H X)
  have hm : b ≫ h ≫ e 1 = m := by rw [h₁, ← Category.assoc, hb, Category.id_comp]
  have w : m.chain.operation ≫ ReducedTest.mark hC = ReducedTest.mark hC := by
    refine Eq.trans (congrArg (· ≫ ReducedTest.mark hC) ?_) (Category.id_comp _)
    refine (congrArg (fun f : C ⟶ C => f.chain.operation) hm.symm).trans (Eq.trans ?_
      (congrArg (fun f : C ⟶ C => f.chain.operation) (hb 1)))
    exact congrArg (b.chain.operation ≫ ·)
      ((congrArg (· ≫ (e 1).chain.operation) hh').trans (Category.id_comp _))
  exact ⟨w, hξ.movesTo_of_line resolvedReduction_map_eq hα hf eK eP (b := F.map b)
    (e := fun i => F.map (e i)) (h := F.map h)
    (fun i => (F.map_comp b (e i)).symm.trans ((congrArg F.map (hb i)).trans (F.map_id C))) hb' hK
    hh hh' ((F.map_comp h (e 0)).symm.trans (congrArg F.map h₀))
    ((F.map_comp h (e 1)).symm.trans ((congrArg F.map h₁).trans (F.map_comp (e 1) m))) w⟩

end SatakeTheory
