/-
Identifications of fixed coloured graphs that are natural in the colours of the discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.NetNaturality
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.VertexReduction

/-!
# Natural identifications of fixed coloured graphs

Two cell decompositions of a surface with discs have naturally isomorphic values when there is an
isomorphism of their fixed coloured graphs for all colours of the discs, which commutes with
morphisms of these colours.  The moves of cell decompositions are such identifications, and they
compose.

## Main definitions

* `ShortProofs.TuraevViroExtended.NaturallyEquivalentNets`: the relation.

## Main results

* `ShortProofs.TuraevViroExtended.NaturallyEquivalentNets.trans`: it is transitive.
* `ShortProofs.TuraevViroExtended.naturallyEquivalentNets_reorient`,
  `naturallyEquivalentNets_rebase`, `naturallyEquivalentNets_eraseVertex`: the moves.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

variable {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']

/-- The fixed coloured graphs of two decompositions are identified by isomorphisms, one for all
boundary values that leave exactly the 2-cells in `S` ordinary, which commute with morphisms of
boundary values.  The map `φ` sends a 2-cell of the second decomposition to the one it stands
for. -/
def NaturallyEquivalentNets (M : CombinatorialMapB D V E F) (o : Orientation M) (base : F → D)
    (M' : CombinatorialMapB D' V' E' F') (o' : Orientation M') (base' : F' → D') (φ : F' → F)
    (S : Set F) : Prop :=
  ∃ T : ∀ Y : F → Option (Center C), (∀ f, Y f = none ↔ f ∈ S) →
      fixedNets k M o base Y ≃ₗ[k] fixedNets k M' o' base' fun f' => Y (φ f'),
    ∀ (Y₁ Y₂ : F → Option (Center C)) (h₁ : ∀ f, Y₁ f = none ↔ f ∈ S)
      (h₂ : ∀ f, Y₂ f = none ↔ f ∈ S) (g : ∀ f, discSource (Y₂ f) ⟶ discSource (Y₁ f))
      (hg : ∀ f, IsDiscHom (Y₂ f) (Y₁ f) (g f)),
      (∀ f (e₁ : Y₁ f = none) (e₂ : Y₂ f = none),
        g f = eqToHom (congrArg discSource (e₂.trans e₁.symm))) →
      ∀ x : fixedNets k M o base Y₁,
        (T Y₂ h₂ ⟨extendedPrecomp g x.1, extendedPrecomp_mem_fixedNets k hg x.2⟩).1 =
          extendedPrecomp (fun f' => g (φ f')) (T Y₁ h₁ x).1

variable {k C} {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {o : Orientation M} {o' : Orientation M'}
  {o'' : Orientation M''} {base : F → D} {base' : F' → D'} {base'' : F'' → D''}

omit [IsAlgClosed k] [IsSpherical C] in
/-- Natural identifications compose. -/
theorem NaturallyEquivalentNets.trans {φ : F' → F} {S : Set F} {ψ : F'' → F'}
    (h : NaturallyEquivalentNets k C M o base M' o' base' φ S)
    (h' : NaturallyEquivalentNets k C M' o' base' M'' o'' base'' ψ (φ ⁻¹' S)) :
    NaturallyEquivalentNets k C M o base M'' o'' base'' (φ ∘ ψ) S := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := h'
  refine ⟨fun Y hY => (T Y hY).trans (T' (fun f' => Y (φ f')) fun f' => hY (φ f')),
    fun Y₁ Y₂ h₁ h₂ g hg hS x => ?_⟩
  exact (congrArg (fun y => (T' _ fun f' => h₂ (φ f')) y |>.1)
    (Subtype.ext (hT Y₁ Y₂ h₁ h₂ g hg hS x))).trans
    (hT' _ _ (fun f' => h₁ (φ f')) (fun f' => h₂ (φ f')) (fun f' => g (φ f'))
      (fun f' => hg (φ f')) (fun f' => hS (φ f')) (T Y₁ h₁ x))

omit [IsAlgClosed k] [IsSpherical C] in
/-- Other orientations of the edges are a natural identification. -/
theorem naturallyEquivalentNets_reorient (o₁ : Orientation M) (S : Set F) :
    NaturallyEquivalentNets k C M o base M o₁ base id S := by
  refine ⟨fun Y _ => ((extendedReorient k M o o₁ base Y).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (map_fixedNets_of_equiv k _ (Equiv.refl V) fun p X =>
      extendedReorient_comp_extendedLoops k o o₁ base Y (loopAt p X))),
    fun Y₁ Y₂ _ _ g _ _ x => ?_⟩
  exact LinearMap.congr_fun (extendedReorient_comp_extendedPrecomp k g) x.1

omit [IsAlgClosed k] [IsSpherical C] in
/-- Other first sides of the ordinary 2-cells are a natural identification. -/
theorem naturallyEquivalentNets_rebase {base₁ : F → D} (S : Set F)
    (h : ∀ f, M.face (base f) = M.face (base₁ f)) (hS : ∀ f, f ∉ S → base f = base₁ f) :
    NaturallyEquivalentNets k C M o base M o base₁ id S := by
  refine ⟨fun Y hY => ((extendedRebase k o h fun f hf => hS f (mt (hY f).2 hf)).submoduleMap
      _).trans (LinearEquiv.ofEq _ _ (map_fixedNets_of_equiv k _ (Equiv.refl V) fun p X =>
      TuraevViro.Excision.extendedRebase_comp_loops k o h _ (loopAt p X))),
    fun Y₁ Y₂ h₁ h₂ g _ hg x => ?_⟩
  exact LinearMap.congr_fun (extendedRebase_comp_extendedPrecomp k h _ _ g hg
    fun f => (h₁ f).trans (h₂ f).symm) x.1

/-- The erasure of a vertex of valency two is a natural identification. -/
theorem naturallyEquivalentNets_eraseVertex
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {ι : D' → D} {d : D} (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (S : Set F) :
    NaturallyEquivalentNets k C M o base M' o' base' (fun f' => M.face (ι (base' f'))) S :=
  let ⟨T, _, hT⟩ := exists_eraseVertex_fixedNets k h ho hbase hbase' hdim
    (face_base_of_compatible h hbase hbase')
  ⟨fun Y _ => T Y, fun Y₁ Y₂ _ _ g hg _ x => hT Y₁ Y₂ g hg x⟩

end ShortProofs.TuraevViroExtended
