/-
The values of a band with a subdivided rim in the row of its discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlatValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RangeTreeEquiv
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimOrder

/-!
# Values in a row

The tree values of the functionals of a band, read in the row of the leaves, do not depend on the
tree over the rim or on the order in which the sides at the inner vertices of its arcs are erased.
So they are one linear map from the space of the surface.

## Main results

* `IsBandIn.exists_rowValue`: **the linear map to the row.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision Set

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

open Classical in
/-- **The linear map to the row.**  The colours of the discs of the rim, in its order, are those
of the row. -/
theorem IsBandIn.exists_rowValue {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    {v : ι → Fin n} {U : DiscClosure K P v} {Y : ι → Center C}
    {Rm κ : Type} [Finite Rm] [Fintype κ] [Nonempty κ] {S : BandShape C Rm κ} {pair : Rm → Rm}
    {b₀ : Rm} {T : TreeShape} {arcs segs : List (List Rm)} {cs : List κ} {Γ : Set K.OrdEdge}
    {j : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι}
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (w : k) (hw : w ≠ 0)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsBandIn S U.toMap U.orientation U.base (U.colours Y) Γ j disc)
    (hs : h.cutRim.IsCutSphere k C U.orientation U.base)
    (hf : IsFullSpine U.toMap {f | U.colours Y f = none} Γ)
    (hconn : ∀ d d', U.toMap.component d = U.toMap.component d')
    (hχ : ∀ d, U.toMap.componentEulerChar (U.toMap.component d) = 2)
    (hjoin : ∀ v w, OnSpine U.toMap Γ v → OnSpine U.toMap Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, U.toMap.edge d ∈ Γ ∧ U.toMap.vert d = a ∧
        U.toMap.vert (U.toMap.flip d) = b) v w)
    (hv : U.toMap.vert (j b₀) ≠ U.toMap.vert (U.toMap.flip (j b₀)))
    (hrim : IsSubdividedRim S pair b₀ T arcs cs segs)
    (hp : ∀ b, pair b ≠ b → U.toMap.flip (j b) = j (pair b))
    (hp' : ∀ b, pair b = b → U.colours Y (U.toMap.face (U.toMap.flip (j b))) ≠ none)
    (hlong : ∃ A ∈ arcs, A.tail ≠ []) :
    let zc : κ → DrinfeldCenter C := fun i =>
      treeColour (leftDualColours (fun i => some (S.colour i)) i)
    ∃ Ψ : LinearMap.range (U.projector k Y r) →ₗ[k]
        (𝟙_ (DrinfeldCenter C) ⟶ listObj id (cs.map zc)),
      ∀ (x : LinearMap.range (U.projector k Y r)) (T' : TreeShape) (σ τ : Rm → Rm) (d : Rm → κ)
        (a : List Rm), (∀ b ∈ a, pair (S.next b) ≠ S.next b) →
        IsTreePathShape { S with sign := rimSign pair arcs } pair
          (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ a)
          b₀ T' σ τ d →
        ∀ (f : 𝟙_ C ⟶ (T'.block σ (fun b => zc (d b)) b₀).1)
          (e : (T'.leaves σ b₀).map (fun b => zc (d b)) = cs.map zc),
        IsBandTreeValue k r w S pair b₀ (rimSign pair arcs)
          (((cs.map fun i => (S.side i).reverse).map fun A => A.tail.reverse).flatten ++ a) T'
          (fun g θ => h.bandFunctional hs g θ r.1 w x.1) (T'.block σ (fun b => zc (d b)) b₀) f →
        (DrinfeldCenter.forget C).map (Ψ x) =
          f ≫ ((TreeShape.flatIso σ (fun b => zc (d b)) T' b₀).hom ≫
            eqToHom (congrArg (listObj id) e)).f := by
  intro zc
  obtain ⟨σ₀, p₀, d₀, hS, hcs⟩ := hrim.exists_treePathShape_perm
    (Ps := (cs.map fun i => (S.side i).reverse) ++ arcs) List.perm_append_comm
  rw [List.map_append, List.flatten_append] at hS
  have e₀ : (T.leaves σ₀ b₀).map (fun b => zc (d₀ b)) = cs.map zc := by
    rw [← hcs, List.map_map]
    rfl
  let B : DrinfeldCenter C := T.block σ₀ (fun b => zc (d₀ b)) b₀
  obtain ⟨e, he⟩ := h.exists_rangeTreeEquiv r w hdim hs hf hconn hχ hjoin hrim.root_cycle hv hp
    hp' hw (fun b hb => hrim.rimSign_pair hb) hS
    (B := B) rfl
  let q : B ≅ (listObj id (cs.map zc) : DrinfeldCenter C) :=
    TreeShape.flatIso σ₀ (fun b => zc (d₀ b)) T b₀ ≪≫ eqToIso (congrArg (listObj id) e₀)
  refine ⟨(e.trans (Linear.homCongr k (Iso.refl (𝟙_ (DrinfeldCenter C))) q)).toLinearMap, fun x T' σ τ d a ha hS' f e' hfv => ?_⟩
  have hfv₀ := he x
  have harc : ∀ b ∈ (arcs.map fun A => A.tail.reverse).flatten, pair (S.next b) ≠ S.next b := by
    intro b hb
    obtain ⟨L, hL, hbL⟩ := List.mem_flatten.1 hb
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hL
    exact (hrim.pair_ne_of_mem_tail hA (List.mem_reverse.1 hbL)).1
  have hne : (arcs.map fun A => A.tail.reverse).flatten ≠ [] := by
    obtain ⟨A, hA, hA'⟩ := hlong
    exact fun e => hA' (List.reverse_eq_nil_iff.1
      (List.flatten_eq_nil_iff.1 e _ (List.mem_map_of_mem hA)))
  obtain ⟨el, hflat⟩ := IsBandTreeValue.flat_eq (k := k) hdim hr hw
    (fun b hb => (List.mem_append.1 hb).elim (ha b) (harc b)) hne rfl rfl hS' hS f
    ((DrinfeldCenter.forget C).map (e x)) hfv hfv₀
  refine Eq.trans (congrArg (DrinfeldCenter.forget C).map (show _ = e x ≫ q.hom from
    congrArg (· ≫ q.hom) (Category.id_comp (e x)))) ?_
  refine (Functor.map_comp _ _ _).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hflat.symm).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (f ≫ ·) ?_)
  refine (Center.comp_f _ _).symm.trans (congrArg Center.Hom.f ?_)
  erw [eqToIso.hom, Category.assoc, eqToHom_trans]
  rfl

end ShortProofs.TuraevViroExtended

end
