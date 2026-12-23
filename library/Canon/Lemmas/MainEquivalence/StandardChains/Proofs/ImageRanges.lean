import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedChainMaps
import Canon.Lemmas.MainEquivalence.StandardChains.UnitMaps
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.ChainSlices

/-!
# Maps from the standard chain at chains with small poles

Let a chain with roots be glued by a cocharacter at the equations of the labels of its steps, which
may meet.  The maps from its outer part to that of a chain over an algebraically closed field whose
steps have small poles come from maps of chains.

## Main results

* `MainEquivalence.mem_range_chainImage`: images of maps of chains.
* `MainEquivalence.mem_range_chainImage_of_units`
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory.Hecke
  SatakeTheory SatakeTheory.LocalHecke
open LanglandsTheory hiding hoPullback
open FactorisationOperation

namespace MainEquivalence

section Operations

variable {ρ ρ' σ σ' : FactorisationOperation.{u + 1}}

/-- The inputs below the part at one of them. -/
theorem inputsBelow_toInputPart (a : heckeInputs ρ) : inputsBelow (toInputPart a) = {a.1} := by
  refine Set.ext fun b => ⟨fun ⟨_, c, _, h, h'⟩ => ?_, ?_⟩
  · have h₁ : b = c := Option.some_injective _ h
    have h₂ : c = a.1 := Option.some_injective _ h'
    exact h₁.trans h₂
  · rintro rfl
    exact ⟨a.2.1, a.1, trivial, rfl, rfl⟩

theorem inputsBelow_comp_eqToHom (h : σ = σ') (o : ρ ⟶ σ) :
    inputsBelow (o ≫ eqToHom h) = inputsBelow o := by
  subst h
  exact congrArg inputsBelow (Category.comp_id o)

/-- Maps to parts with all inputs, between equal operations. -/
theorem inputsBelow_conj (h : ρ' = ρ) (h' : σ = σ') {o : ρ ⟶ σ}
    (ho : inputsBelow o = heckeInputs ρ) :
    inputsBelow (eqToHom h ≫ o ≫ eqToHom h') = heckeInputs ρ' := by
  subst h
  exact (congrArg inputsBelow (Category.id_comp _)).trans
    ((inputsBelow_comp_eqToHom h' o).trans ho)

/-- Maps to parts with all labels, between equal operations. -/
theorem surjective_labelMap_conj (h : ρ' = ρ) (h' : σ = σ') {o : ρ ⟶ σ}
    (ho : Function.Surjective (labelMap o)) :
    Function.Surjective (labelMap (eqToHom h ≫ o ≫ eqToHom h')) := by
  subst h h'
  exact (congrArg (fun o => Function.Surjective (labelMap o))
    ((Category.id_comp _).trans (Category.comp_id o))).mpr ho

theorem inputsBelow_id : inputsBelow (𝟙 ρ) = heckeInputs ρ :=
  Set.Subset.antisymm inputsBelow_subset fun a ha => ⟨ha.1, a, trivial, rfl, ha.2⟩

/-- The multiplicity of an input, along the identity. -/
theorem setMultiplicity_inputsOver_id (e : Fin ρ.src.index.card → Label ρ → ℤ)
    {a : Fin ρ.src.index.card} (ha : a ∈ heckeInputs ρ) (i : Label ρ) :
    setMultiplicity e (inputsOver (𝟙 ρ) {a}) i = e a i := by
  have h : inputsOver (𝟙 ρ) {a} = {a} := by
    refine Set.ext fun b => ⟨fun ⟨_, c, h₁, h₂, _⟩ => ?_, ?_⟩
    · exact (Option.some_injective _ h₂).trans h₁
    · rintro rfl
      exact ⟨ha.1, b, rfl, rfl, ha.2⟩
  rw [h, setMultiplicity, finsum_mem_singleton]

end Operations

section Chains

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GrpObj G]

/-- The points of a chain with a map to a part. -/
theorem points_eq_of_comp {A B B' : ChainPoint.{u, v} X G} (q : ChainPoint.Hom B B') [IsIso q.map]
    (hq : Function.Surjective (labelMap q.operation)) (t : ChainPoint.Hom A B')
    {o : A.operation ⟶ B.operation} {g : A.algebra ⟶ B.algebra}
    (ho : t.operation = o ≫ q.operation) (hg : t.map = g ≫ q.map) (i : Label B.operation) :
    B.points i = testHom g ≫ A.points (labelMap o i) := by
  obtain ⟨i, rfl⟩ := hq i
  have h := (q.points_eq i).symm.trans (t.points_eq i)
  rw [ho, hg, PuncturedDiscData.testHom_comp, Category.assoc, labelMap_comp] at h
  have : IsIso (testHom q.map) := (algSpec (CommRingCat.of k)).map_isIso q.map.op
  exact (cancel_epi _).1 h

/-- Maps to a part come from the whole when they do so after a map of chains. -/
theorem exists_chainHom_of_comp {S W B B' : ChainPoint.{u, v} X G} (m : ChainPoint.Hom S W)
    (g : ChainPoint.Hom W B') (q : ChainPoint.Hom B B') [IsIso q.map]
    {o : W.operation ⟶ B.operation} (ho : g.operation = o ≫ q.operation) {f : ChainPoint.Hom S B}
    (hf : f.operation = m.operation ≫ o)
    (hf' : ChainPoint.Hom.comp f q = ChainPoint.Hom.comp m g) :
    ∃ χ : ChainPoint.Hom W B, χ.operation = o ∧ ChainPoint.Hom.comp χ q = g := by
  have hm : f.map = m.map ≫ g.map ≫ inv q.map := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact congrArg ChainPoint.Hom.map hf'
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor m f o
    (g.map ≫ inv q.map) hf.symm hm.symm
  refine ⟨χ, h₁, (LanglandsSpectral.ChainPoint.existsUnique_factor m (ChainPoint.Hom.comp m g)
    g.operation g.map rfl rfl).unique ⟨(congrArg (· ≫ _) h₁).trans ho.symm, ?_, ?_⟩ ⟨rfl, rfl, rfl⟩⟩
  · exact (congrArg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))
  · rw [← hf', ← h₃]
    exact (Category.assoc (obj := ChainPoint.{u, v} X G) m χ q).symm

end Chains

section Images

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}}

/-- The map to an image, on operations. -/
theorem operation_toImage (o : ρ ⟶ σ) (y : (localFibre hL ρ).obj) :
    (RootedChainPoint.Hom.chain (toImage hL o y)).operation =
      eqToHom y.2 ≫ o ≫ eqToHom ((localTransport hL o).obj y).2.symm :=
  congrArg Prod.fst (map_transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) o y)

/-- It does not change the algebra. -/
theorem isIso_map_toImage (o : ρ ⟶ σ) (y : (localFibre hL ρ).obj) :
    IsIso (RootedChainPoint.Hom.chain (toImage hL o y)).map :=
  isIso_map_transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) o y

/-- The parts of a chain at its inputs. -/
theorem exists_inputPart {P : ChainPoint.{u, u + 1} X (hopfGroup k H) → Prop}
    {y : (localFibre hL ρ).obj}
    (hP : ∀ a : heckeInputs ρ, P ((localTransport hL (toInputPart a)).obj y).1.chain) :
    ∀ a ∈ heckeInputs y.1.chain.operation, ∃ (C : ChainPoint.{u, u + 1} X (hopfGroup k H))
      (m : ChainPoint.Hom y.1.chain C), IsIso m.map ∧ inputsBelow m.operation = {a} ∧
        (FactorisationOperation.colour C.operation).isHecke = true ∧ P C := by
  obtain ⟨y, rfl⟩ := y
  intro a ha
  have h := hP ⟨a, ha⟩
  have h₁ := isIso_map_toImage hL (toInputPart ⟨a, ha⟩) ⟨y, rfl⟩
  refine ⟨_, RootedChainPoint.Hom.chain (toImage hL (toInputPart ⟨a, ha⟩) ⟨y, rfl⟩), h₁, ?_, ?_, h⟩
  · have h₂ := operation_toImage hL (toInputPart ⟨a, ha⟩) ⟨y, rfl⟩
    rw [h₂]
    exact (congrArg inputsBelow (Category.id_comp _)).trans
      ((inputsBelow_comp_eqToHom _ _).trans (inputsBelow_toInputPart ⟨a, ha⟩))
  · have h := ((localTransport hL (toInputPart ⟨a, ha⟩)).obj ⟨y, rfl⟩).2
    exact (congrArg (fun σ => (FactorisationOperation.colour σ).isHecke = true) h).mpr ha.1

/-- Maps of images that come from maps of chains. -/
theorem mem_range_chainImage {o : ρ ⟶ σ} {w y : (localFibre hL ρ).obj}
    {t : (chainMaps hL ((localTransport hL o).obj w)).obj ((localTransport hL o).obj y)}
    {χ : ChainPoint.Hom w.1.chain y.1.chain} (hχ : χ.operation = eqToHom (w.2.trans y.2.symm))
    (h : ChainPoint.Hom.comp χ (RootedChainPoint.Hom.chain (toImage hL o y)) =
      ChainPoint.Hom.comp (RootedChainPoint.Hom.chain (toImage hL o w)) t.1) :
    t ∈ Set.range ((chainImage hL o w).app y) :=
  ⟨⟨χ, hχ⟩, (existsUnique_chainImage hL o ⟨χ, hχ⟩).unique (comp_chainImage hL o _) h.symm⟩

end Images

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {κ : Λ →+ ℤ} {ρ : FactorisationOperation.{u + 1}}
  (hρ : (FactorisationOperation.colour ρ).isHecke = true)
  {j : Fin ρ.src.index.card → Label ρ}
  (hj : ∀ a ∈ heckeInputs ρ, ∀ i, Reaches ρ a i → i = j a)
  {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {hx : IsClusterDisjoint X (FactorisationOperation.colour ρ) x} (z : LabelFunctions hx)
  (hz : ∀ i (n : ChainNode ρ), n.support = {i} → n.punctured = ∅ →
    graphsFunctionsIdeal (n.disc x) = Ideal.span {z.fn i n})
  (e : Fin ρ.src.index.card → Label ρ → ℤ) (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j)

open Classical in
include hH hρ hj hz in
/-- **Maps from the standard chain** to the outer part of a chain over an algebraically closed field
whose steps have small poles come from maps of chains. -/
theorem mem_range_chainImage_of_units
    (hm : ∀ a ∈ heckeInputs ρ, ∀ i, e a i = if i = j a then 1 else 0)
    {w y : (localFibre hL ρ).obj} (m : ChainPoint.Hom ((z.units e he).chain T κ) w.1.chain)
    (hmw : m.operation = eqToHom w.2.symm) {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (hK : y.1.chain.algebra ≅ CommAlgCat.of k K)
    (hP : ∀ a : heckeInputs ρ,
      HasSmallPoles T κ ((localTransport hL (toInputPart a)).obj y).1.chain)
    (t : (chainMaps hL ((localTransport hL (toOutputPart ρ)).obj w)).obj
      ((localTransport hL (toOutputPart ρ)).obj y)) :
    t ∈ Set.range ((chainImage hL (toOutputPart ρ) w).app y) := by
  obtain ⟨y, rfl⟩ := y
  let o := toOutputPart (((RootedChainPoint.toBase k H X) ⋙ CategoryTheory.Prod.fst _ _).obj y)
  let Y : (localFibre hL _).obj := ⟨y, rfl⟩
  let q := RootedChainPoint.Hom.chain (toImage hL o Y)
  let u := RootedChainPoint.Hom.chain (toImage hL o w)
  have : IsIso q.map := isIso_map_toImage hL o Y
  have hq : q.operation = eqToHom rfl ≫ o ≫ eqToHom ((localTransport hL o).obj Y).2.symm :=
    operation_toImage hL o Y
  have hto : (ChainPoint.Hom.comp u t.1).operation = eqToHom w.2 ≫ q.operation :=
    (congrArg₂ (· ≫ ·) (operation_toImage hL o w) t.2).trans ((eqToHom_conj_comp o _ _ _ w.2
      rfl ((localTransport hL o).obj Y).2.symm).trans (congrArg (_ ≫ ·) hq.symm))
  have : IsArtinianRing y.chain.algebra :=
    (CommAlgCat.algEquivOfIso hK).symm.surjective.isArtinianRing
  have hs (c : ChainNode y.chain.operation) := exists_section_of_isAlgClosed
    (D := (aroundAll c ∅).disc y.chain.points) (by simp [ChainNode.pointsAt]) hK
    (y.chain.torsor (aroundAll c ∅))
  have hq' : Function.Surjective (labelMap q.operation) := by
    rw [hq]
    exact surjective_labelMap_conj _ _ fun i => ⟨i, rfl⟩
  have hqi : inputsBelow q.operation = heckeInputs y.chain.operation := by
    rw [hq]
    exact inputsBelow_conj _ _ (inputsBelow_toOutputPart _)
  let g := ChainPoint.Hom.comp u t.1
  have hto' : (ChainPoint.Hom.comp m g).operation = 𝟙 _ ≫ q.operation := by
    refine (congrArg₂ (· ≫ ·) hmw hto).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))
  have htm : (ChainPoint.Hom.comp m g).map =
      ((ChainPoint.Hom.comp m g).map ≫ inv q.map) ≫ q.map := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hB' : (FactorisationOperation.colour
      ((localTransport hL o).obj Y).1.chain.operation).isHecke = true := by
    have h := ((localTransport hL o).obj Y).2
    exact (congrArg (fun σ => (FactorisationOperation.colour σ).isHecke = true) h).mpr hρ
  obtain ⟨f, hf, -, hfq⟩ := exists_chainHom_of_units (B := y.chain) (o := 𝟙 _)
    (g := (ChainPoint.Hom.comp m g).map ≫ inv q.map) hH hρ (exists_inputPart hL hP) hj hs z hz e he
    (points_eq_of_comp q hq' (ChainPoint.Hom.comp m g) hto' htm) q (ChainPoint.Hom.comp m g) hto'
    htm hqi hq' hB' fun a ha i => (setMultiplicity_inputsOver_id e ha i).trans (hm a ha i)
  have hfo : f.operation = m.operation ≫ eqToHom w.2 :=
    hf.trans ((congrArg (· ≫ _) hmw).trans (eqToHom_trans _ _)).symm
  obtain ⟨χ, hχ, h⟩ := exists_chainHom_of_comp m g q hto hfo hfq
  exact mem_range_chainImage hL hχ h

end MainEquivalence

end
