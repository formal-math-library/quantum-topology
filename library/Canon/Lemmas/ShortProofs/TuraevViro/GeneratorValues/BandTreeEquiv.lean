/-
The fixed coloured graphs of a decomposition with a band as morphisms of the centre.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutRegions
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReduceBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StateNets

/-!
# The value of a band as an equivalence

A sphere with a band whose spine is a connected graph with one cycle of the rim reduces, away from
the spine, to one cell around a band of the same shape, and the fixed coloured graphs keep the
functionals of the band.  Erasing vertices of valency two of that cell, read for signs that run
through them, down to a tree sphere then identifies the fixed graphs with the morphisms of the centre out of the unit, by their tree values.

## Main results

* `VertexChain.exists_fixedNets_equiv`: a chain identifies the fixed graphs.
* `IsOneCellBand.exists_treeEquiv`: one cell around a band.
* `IsBandIn.exists_oneCellBand`: the reduction to one cell.
* `IsBandIn.exists_bandTreeEquiv`: **the equivalence.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- **A chain identifies the fixed graphs.** -/
theorem VertexChain.exists_fixedNets_equiv {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M} {o' : Orientation M'} {base : F → D}
    {base' : F' → D'} {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D}
    {l : List D} {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
    (P : VertexChain k M o base Z M' o' base' Z' ι l T)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hb : ∀ f, M.face (base f) = f) :
    ∃ e : fixedNets k M o base Z ≃ₗ[k] fixedNets k M' o' base' Z', ∀ x, (e x).1 = T x.1 := by
  induction P with
  | refl => exact ⟨LinearEquiv.refl k _, fun _ => rfl⟩
  | step h ho hbase hbase₁ hY _ ih =>
    obtain rfl := (funext hY).symm
    obtain ⟨E, hE, -⟩ := exists_eraseVertex_fixedNets k h ho hbase hbase₁ hdim hb
    obtain ⟨e, he⟩ := ih hbase₁
    exact ⟨(E _).trans e, fun x => (he _).trans (congrArg _ (hE _ x))⟩

variable {Rm κ : Type t} [Finite Rm] [Fintype κ] {S : BandShape C Rm κ} {pair : Rm → Rm}
  {b₀ : Rm} {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {Γ : Set E} {j : Rm → D} {disc : κ → F}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)

include hdim

/-- **One cell around a band**: by a chain to a tree sphere the fixed graphs are the morphisms of
the centre, through their tree values. -/
theorem IsOneCellBand.exists_treeEquiv (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc)
    {p : Orientation M} {sgn : Rm → Bool} (hp : ∀ b, p.1 (M.flip (j b)) = sgn b)
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'}
    {base' : F' → D'} {Z' : F' → Option (Center C)} {ι : D' → D} {l : List Rm}
    {L : extendedSpace k C M p base.1 (leftDualColours Y) →ₗ[k]
      extendedSpace k C M' o' base' Z'}
    (P : VertexChain k M p base.1 (leftDualColours Y) M' o' base' Z' ι (l.map j) L) {f₀ : F'}
    {T : TreeShape} (hT : IsTreeSphere M' base' Z' f₀ T) {B : DrinfeldCenter C}
    (hB : treeObject M' base' Z' f₀ T = B) :
    ∃ e : fixedNets k M o base.1 (leftDualColours Y) ≃ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ B),
      ∀ x, IsBandTreeValue k r w S pair b₀ sgn l T (fun g θ => h.band.bandNet h.sphere g θ r w x.1) B
        ((DrinfeldCenter.forget C).map (e x)) := by
  subst hB
  obtain ⟨e, he⟩ := P.exists_fixedNets_equiv hdim base.2
  let τ := ((extendedReorient k M o p base.1 (leftDualColours Y)).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (map_fixedNets_of_equiv k _ (Equiv.refl V) fun q X =>
      extendedReorient_comp_extendedLoops k o p base.1 (leftDualColours Y) (loopAt q X)))
  refine ⟨(τ.trans e).trans (treeNetEquiv k o' hT hdim), fun x => ?_⟩
  refine ⟨D, V, E, F, ‹_›, M, o, base, Y, Γ, j, disc, h, p, hp, x, fun _ _ => rfl, D', V', E', F', ‹_›,
    M', o', base', Z', ι, L, f₀, hT, rfl, P, ?_⟩
  exact (congrArg (evalTree k o' hT) (he (τ x))).trans (Category.comp_id _).symm

omit hdim [IsSpherical C] in
/-- The cut of one cell around a band with one cycle of the rim is a connected sphere. -/
theorem IsCutRim.sphere_of_one_cell {A : Set F} {ν : Equiv.Perm Rm} (h : IsCutRim M A Γ j ν)
    (hA : ∀ f g, f ∈ A → g ∈ A → f = g) (hcover : ∀ e, e ∈ Γ)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid ν), q = q') (b₀ : Rm) :
    (∀ x y, h.cutMap.component x = h.cutMap.component y) ∧
      ∀ x, h.cutMap.componentEulerChar (h.cutMap.component x) = 2 := by
  have hrim : ∀ d : {d : D // M.face d ∈ A}, ∃ b, j b = d.1 :=
    fun d => h.mem_range.2 ⟨d.2, hcover _⟩
  have hc : ∀ x, h.cutMap.component x = h.cutMap.component (.inr b₀) := by
    rintro (d | b)
    · obtain ⟨b, hb⟩ := hrim d
      rw [show d = ⟨j b, h.face_rim b⟩ from Subtype.ext hb.symm, h.component_inl_rim]
      exact h.component_inr_eq (Quotient.exact (hroot (Quotient.mk _ b) (Quotient.mk _ b₀)))
    · exact h.component_inr_eq (Quotient.exact (hroot (Quotient.mk _ b) (Quotient.mk _ b₀)))
  refine ⟨fun x y => (hc x).trans (hc y).symm, fun x => ?_⟩
  have huniv : {y | h.cutMap.component y = h.cutMap.component x} = Set.univ :=
    Set.eq_univ_of_forall fun y => (hc y).trans (hc x).symm
  have hedge : Function.Bijective fun b => h.cutMap.edge (.inr b) := by
    refine ⟨fun b b' e => ?_, fun e => ?_⟩
    · rcases (h.cutMap.edge_eq_iff _ _).1 e with e | e
      · exact (Sum.inr_injective e).symm
      · exact absurd e Sum.inr_ne_inl
    · obtain ⟨d | b, rfl⟩ := h.cutMap.edge_surjective e
      · obtain ⟨b, hb⟩ := hrim d
        obtain rfl : d = ⟨j b, h.face_rim b⟩ := Subtype.ext hb.symm
        exact ⟨b, (h.cutMap.edge_eq_iff _ _).2 (Or.inr rfl)⟩
      · exact ⟨b, rfl⟩
  have hv : ∀ v, OnSpine M Γ v := fun v => by
    obtain ⟨d, hd⟩ := M.vert_surjective v
    exact ⟨d, hd, hcover _⟩
  have hnone : Nat.card {v // ¬OnSpine M Γ v} = 0 :=
    Nat.card_eq_zero.2 (Or.inl ⟨fun v => v.2 (hv v.1)⟩)
  have hone : Nat.card {f : F // f ∈ A} = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => Subtype.ext (hA _ _ f.2 g.2)⟩,
      ⟨⟨_, h.face_rim b₀⟩⟩⟩
  have hq : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ν)) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨hroot⟩, ⟨Quotient.mk _ b₀⟩⟩
  have : Finite F := Finite.of_surjective _ M.face_surjective
  rw [CombinatorialMapB.componentEulerChar, huniv, Set.image_univ, Set.image_univ, Set.image_univ,
    h.cutMap.vert_surjective.range_eq, h.cutMap.edge_surjective.range_eq,
    h.cutMap.face_surjective.range_eq, Set.ncard_univ, Set.ncard_univ, Set.ncard_univ,
    h.natCard_cutMap_vertices, ← Nat.card_eq_of_bijective _ hedge, Nat.card_sum, hnone, hone, hq]
  push_cast
  ring

open Classical in
/-- **A band on a sphere reduces to one cell**: a sphere with a band whose spine is a connected
full graph with one cycle of the rim has the fixed graphs of one cell around a band of the same
shape, with the same functionals. -/
theorem IsBandIn.exists_oneCellBand (h : IsBandIn S M o base Y Γ j disc)
    (hs : h.cutRim.IsCutSphere k C o base) (hf : IsFullSpine M {f | Y f = none} Γ)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hv : M.vert (j b₀) ≠ M.vert (M.flip (j b₀)))
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none) (hw : w ≠ 0) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
      (Y' : F' → Option (Center C)) (Γ' : Set E') (j' : Rm → D') (disc' : κ → F')
      (h' : IsOneCellBand k S pair b₀ M' o' base' Y' Γ' j' disc')
      (e : fixedNets k M o base.1 (leftDualColours Y) ≃ₗ[k]
        fixedNets k M' o' base'.1 (leftDualColours Y')),
      ∀ x g θ, h'.band.bandNet h'.sphere g θ r w (e x).1 = h.bandNet hs g θ r w x.1 := by
  have hne : Γ.Nonempty := ⟨_, h.cutRim.edge_rim b₀⟩
  obtain ⟨X, hX₁, hX₂, hX₃, -⟩ := h.cutRim.exists_reduced_of_graph hf hconn hχ hne hjoin
  let := X.finite
  obtain ⟨o', base', ψ, n, hR, hψ, hA, -, -⟩ := X.reduces.exists_readsBands (k := k) (C := C) hdim o
    base
  -- one kept cell
  have hcell : ∀ f g : F, f ∈ {f | Y f = none} → g ∈ {f | Y f = none} →
      X.cellMap f = X.cellMap g := fun f g hf' hg' => by
    obtain ⟨d, rfl⟩ := M.face_surjective f
    obtain ⟨d', rfl⟩ := M.face_surjective g
    refine (hX₃ _ _).2 (Or.inr ⟨⟨d, hf'⟩, ⟨d', hg'⟩, rfl, rfl, ?_⟩)
    obtain ⟨b, hb⟩ := h.cutRim.exists_component_eq_inr hconn hne (.inl ⟨d, hf'⟩)
    obtain ⟨b', hb'⟩ := h.cutRim.exists_component_eq_inr hconn hne (.inl ⟨d', hg'⟩)
    rw [hb, hb']
    exact h.cutRim.component_inr_eq (Quotient.exact (hroot (Quotient.mk _ b) (Quotient.mk _ b')))
  have hone : ∀ f f', Y (ψ f) = none → Y (ψ f') = none → f = f' := fun f f' hf' hg' => by
    rw [← hψ f, ← hψ f']
    exact hcell _ _ hf' hg'
  -- the first side of the cell
  obtain ⟨x₀, hx₀⟩ := (hX₂ (j b₀)).2 (h.cutRim.edge_rim b₀)
  have hx₀A : X.map.face x₀ ∈ X.cells := by
    rw [← X.reduces.face_apply, hx₀, X.reduces.mem_cells]
    exact h.cutRim.face_rim b₀
  let base₂ : {b : X.Cell → X.Dart // ∀ f, X.map.face (b f) = f} :=
    ⟨Function.update (β := fun _ => X.Dart) base'.1 (X.map.face x₀) x₀, fun f => by
      by_cases e : f = X.map.face x₀
      · rw [e, Function.update_self]
      · rw [Function.update_of_ne e, base'.2]⟩
  have hreb : ReadsBands k C X.map o' base' X.cells X.spine X.map o' base₂ id id 0 :=
    readsBands_rebase fun f hf' => (Function.update_of_ne
      (show f ≠ X.map.face x₀ from fun e => hf' (e ▸ hx₀A)) _ _).symm
  obtain ⟨T, -, hTb⟩ := hR.trans hA X.reduces.mem_spine hreb
  obtain ⟨Γ', j', disc', h', hs', hΓ', hj', -, hval⟩ :=
    hTb Y (fun _ => Iff.rfl) S Γ j disc h subset_rfl hs
  have hj'' : ∀ b, X.dartBelow (j' b) = j b := hj'
  have hinj : Function.Injective X.dartBelow := X.reduces.injective
  have hall : ∀ e, e ∈ Γ' := fun e => by
    obtain ⟨x, rfl⟩ := X.map.edge_surjective e
    exact (hΓ' x).2 ((hX₂ _).1 ⟨x, rfl⟩)
  have hflip : ∀ b, X.dartBelow (X.map.flip (j' b)) = M.flip (j b) := fun b => by
    rw [X.flip_apply, hj'']
  have hdisc : ∀ x, Y (M.face (X.dartBelow x)) ≠ none → Y (ψ (X.map.face x)) ≠ none := fun x hx e =>
    hx ((X.reduces.mem_cells _).1 (by rw [X.reduces.face_apply]; exact (hA _).2 e))
  obtain ⟨hcomp, heuler⟩ := h'.cutRim.sphere_of_one_cell (fun f g => hone f g) hall hroot b₀
  have key : IsOneCellBand k S pair b₀ X.map o' base₂ (fun f => Y (ψ f)) Γ' j' disc' := by
    refine ⟨h', hs', hone, fun e => ?_, fun b hb => hinj ?_,
      fun b hb => hdisc _ (by rw [hflip]; exact hpair' b hb), ?_, ?_, hroot, hcomp, heuler⟩
    · obtain ⟨x, rfl⟩ := X.map.edge_surjective e
      have hxΓ : M.edge (X.dartBelow x) ∈ Γ := (hX₂ _).1 ⟨x, rfl⟩
      rcases hf.face_or _ hxΓ with hxA | hxA
      · obtain ⟨b, hb⟩ := h.cutRim.mem_range.2 ⟨hxA, hxΓ⟩
        exact ⟨b, congrArg _ (hinj ((hj'' b).trans hb))⟩
      · obtain ⟨b, hb⟩ := h.cutRim.mem_range.2 ⟨hxA, by rwa [M.edge_flip_eq]⟩
        refine ⟨b, ?_⟩
        rw [hinj ((hj'' b).trans (hb.trans (X.flip_apply x).symm)), X.map.edge_flip_eq]
    · rw [hflip, hj'', hpair b hb]
    · obtain rfl : x₀ = j' b₀ := hinj (hx₀.trans (hj'' b₀).symm)
      simp only [base₂, Function.update_self]
    · rw [Ne, X.reduces.vert_eq_iff, hflip, hj'']
      exact hv
  refine ⟨X.Dart, X.Vertex, X.Edge, X.Cell, X.finite, X.map, o', base₂, fun f => Y (ψ f), Γ', j',
    disc', key, (T (leftDualColours Y) (leftDualColours_eq_none_iff fun _ => Iff.rfl)).trans
      (LinearEquiv.smulOfUnit (Units.mk0 w hw ^ (n + 0))), fun x g θ => ?_⟩
  refine Eq.trans ?_ (hval g θ r w x).symm
  exact (map_smul (key.band.bandNet key.sphere g θ r w) _ _).trans (smul_eq_mul _ _)

/-- **The fixed graphs of a decomposition with a band as morphisms of the centre**, through their
tree values, when the erasures of the listed vertices in one cell around a band of this shape
leave tree spheres with the block `B`. -/
theorem IsBandIn.exists_bandTreeEquiv (h : IsBandIn S M o base Y Γ j disc)
    (hs : h.cutRim.IsCutSphere k C o base) (hf : IsFullSpine M {f | Y f = none} Γ)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hv : M.vert (j b₀) ≠ M.vert (M.flip (j b₀)))
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none) (hw : w ≠ 0)
    {sgn : Rm → Bool} (hsgn : ∀ b, pair b ≠ b → sgn (pair b) = !sgn b) {l : List Rm}
    {T : TreeShape} {B : DrinfeldCenter C}
    (htree : ∀ {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
      {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      {Y' : F' → Option (Center C)} {Γ' : Set E'} {j' : Rm → D'} {disc' : κ → F'},
      IsOneCellBand k { S with sign := sgn } pair b₀ M' o' base' Y' Γ' j' disc' →
      ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
        (o₁ : Orientation M₁) (base₁ : F₁ → D₁) (Z₁ : F₁ → Option (Center C)) (ι : D₁ → D')
        (L : extendedSpace k C M' o' base'.1 (leftDualColours Y') →ₗ[k]
          extendedSpace k C M₁ o₁ base₁ Z₁) (f₀ : F₁) (_ : IsTreeSphere M₁ base₁ Z₁ f₀ T),
        VertexChain k M' o' base'.1 (leftDualColours Y') M₁ o₁ base₁ Z₁ ι (l.map j') L ∧
          treeObject M₁ base₁ Z₁ f₀ T = B) :
    ∃ e : fixedNets k M o base.1 (leftDualColours Y) ≃ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ B),
      ∀ x, IsBandTreeValue k r w S pair b₀ sgn l T (fun g θ => h.bandNet hs g θ r w x.1) B
        ((DrinfeldCenter.forget C).map (e x)) := by
  obtain ⟨D', V', E', F', _, M', o', base', Y', Γ', j', disc', h', e, he⟩ :=
    h.exists_oneCellBand r w hdim hs hf hconn hχ hjoin hroot hv hpair hpair' hw
  obtain ⟨p, hp⟩ := h'.exists_orientation hsgn
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, Z₁, ι, L, f₀, hT, P, hB⟩ := htree (h'.reorient hp)
  obtain ⟨e', he'⟩ := h'.exists_treeEquiv r w hdim hp P hT hB
  refine ⟨e.trans e', fun x => ?_⟩
  have := he' (e x)
  simp only [he] at this
  exact this

end ShortProofs.TuraevViroExtended
