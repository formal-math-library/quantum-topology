/-
Pieces with values of pants or of annuli as parts glued along tubes.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AnnulusRimValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GluedAnnulus
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsGlue

/-!
# Parts with known values

A map with the values of pants, and a state with a value on the annulus, come with a band whose
rim is read from the outer circle, the shape of that rim and the tree values of the states.  These
are what gluing along a tube asks of a part.

## Main results

* `IsBandIn.bandNet_stateNetEquiv`: functionals of graphs of states.
* `IsPantsValue.exists_part`: **pants as a part.**
* `IsAnnulusValue.exists_part`: **an annulus as a part**: it bends to a multiple of the identity.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsSpherical C] in
/-- **The functional of the graph of a state** is that of the state. -/
theorem IsBandIn.bandNet_stateNetEquiv {Rm κ D V E F : Type t} [Finite Rm] [Fintype κ] [Finite D]
    {S : BandShape C Rm κ} {M : CombinatorialMapB D V E F} {o : Orientation M}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {Z : F → Option (Center C)} {Γ : Set E}
    {j : Rm → D} {disc : κ → F} (h : IsBandIn S M o base Z Γ j disc)
    (hs : h.cutRim.IsCutSphere k C o base)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) (w : k)
    (x : extendedStateSpace k C M o base Z) :
    h.bandNet hs g θ r w (stateNetEquiv k M o base Z r x) = h.bandFunctional hs g θ r.1 w x :=
  congrArg (h.bandFunctional hs g θ r.1 w) (LinearEquiv.symm_apply_apply _ x)

section Part

variable {n : ℕ} {ι : Type} [Fintype ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
  {U : DiscClosure K P v} {Y : ι → Center C} {Γ : Set K.OrdEdge}

open Classical in
/-- **Pants as a part**: the band of values of pants, its rim and shape read from the outer
circle, and the values of the states. -/
theorem IsPantsValue.exists_part {N : ℕ} {Q : Fin 5 → Fin (N + 1) → K.Dart} {cU cL cR : ι}
    {y L R : DrinfeldCenter C} {a : (Y cU : DrinfeldCenter C) ≅ y}
    {b : (Y cL : DrinfeldCenter C) ≅ L} {c : (Y cR : DrinfeldCenter C) ≅ R}
    {Φ : LinearMap.range (U.projector k Y r) →ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (L ⊗ R))}
    (hΦ : IsPantsValue r w U Y Γ Q cU cL cR a b c Φ) :
    ∃ (Rm : Type) (_ : Finite Rm) (S : BandShape C Rm ι) (j : Rm → K.Dart)
      (h : IsBandIn S U.toMap U.orientation U.base (U.colours Y) Γ j fun i => Sum.inr i)
      (hs : h.cutRim.IsCutSphere k C U.orientation U.base)
      (pair : Rm → Rm) (b₀ b₁ : Rm) (A₁ A₂ CL CR CU : List Rm)
      (σ p : Rm → Rm) (d : Rm → ι) (hy : S.colour cU = Y cU) (hL : S.colour cL = Y cL)
      (hR : S.colour cR = Y cR),
      let z : ι → DrinfeldCenter C := fun i =>
        treeColour (leftDualColours (fun i => some (S.colour i)) i)
      IsPantsRim S pair b₀ A₁ A₂ CL CR CU cL cR cU ∧
      [A₁, A₂, CL, CR, CU].map (List.map j) = (List.ofFn Q).map List.ofFn ∧
      CU.head? = some b₁ ∧ U.toMap.vert (j b₁) ≠ U.toMap.vert (U.toMap.flip (j b₁)) ∧
      (∀ b, pair b ≠ b → U.toMap.flip (j b) = j (pair b)) ∧
      (∀ b, pair b = b → U.colours Y (U.toMap.face (U.toMap.flip (j b))) ≠ none) ∧
      (∀ b, pair b ≠ b → rimSign pair [A₁, A₂] (pair b) = !rimSign pair [A₁, A₂] b) ∧
      IsSubdividedRim S pair b₁ (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) [A₁, A₂]
        [cU, cL, cR] [CU, A₁, CL, (A₁.map pair).reverse, A₂, CR, (A₂.map pair).reverse] ∧
      ([A₁, A₂, CL, CR] ++ [(S.side cU).reverse]).Perm (rimPaths S [A₁, A₂] [cU, cL, cR]) ∧
      IsTreePathShape { S with sign := rimSign pair [A₁, A₂] } pair
        (pathSides ([A₁, A₂, CL, CR] ++ [(S.side cU).reverse])) b₁
        (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) σ p d ∧
      ((TreeShape.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))).leaves σ b₁).map d =
        [cU, cL, cR] ∧
      ((TreeShape.spike (.leaf .nil) (.spike (.leaf .nil) .nil)).block σ
        (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) (σ b₁) :
          DrinfeldCenter C) = (z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _) ∧
      ∀ x, ∃ f : 𝟙_ (DrinfeldCenter C) ⟶ z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _)),
        IsBandTreeValue k r w S pair b₁ (rimSign pair [A₁, A₂])
          (rimSides S [A₁, A₂] [cL, cR, cU])
          (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)))
          (fun g θ => h.bandNet hs g θ r w
            (stateNetEquiv k U.toMap U.orientation U.base (U.colours Y) r x.1))
          (z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ ((z cR ⊗ 𝟙_ _) ⊗ 𝟙_ _)) : DrinfeldCenter C)
          ((DrinfeldCenter.forget C).map f) ∧
        Φ x = f ≫ pantsLegs
          ((leafColourIso (S.colour cU : DrinfeldCenter C)).hom ≫ (eqToIso hy ≪≫ a).hom)
          ((leafColourIso (S.colour cL : DrinfeldCenter C)).hom ≫ (eqToIso hL ≪≫ b).hom)
          ((leafColourIso (S.colour cR : DrinfeldCenter C)).hom ≫ (eqToIso hR ≪≫ c).hom) := by
  obtain ⟨Rm, _, S, j, h, hs, pair, b₀, b₁, A₁, A₂, CL, CR, CU, hy, hL, hR, hP, hQ, hpair,
    hpair', hb₁, hval⟩ := hΦ
  have : Nonempty ι := ⟨cU⟩
  obtain ⟨sL, sR, sU⟩ := hP.side
  have hrim := hP.subdivided_outer hb₁
  have hperm : ([A₁, A₂, CL, CR] ++ [(S.side cU).reverse]).Perm
      (rimPaths S [A₁, A₂] [cU, cL, cR]) := by
    simp only [rimPaths, List.map_cons, List.map_nil, sL, sR, sU, List.reverse_reverse]
    exact List.Perm.append_left [A₁, A₂] (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_]))
  obtain ⟨σ, p, d, hS, hd, -⟩ := hrim.exists_treePathShape_forall_perm
  refine ⟨Rm, ‹_›, S, j, h, hs, pair, b₀, b₁, A₁, A₂, CL, CR, CU, σ, p, d, hy, hL, hR, hP, hQ,
    hb₁, fun e => (j b₁).2.1 e, hpair, hpair', fun _ hb => hP.subdivided.rimSign_pair hb, hrim,
    hperm, hS _ hperm, hd, ?_, fun x => ?_⟩
  · simp only [TreeShape.leaves, TreeShape.last, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.cons.injEq, and_true] at hd
    simp only [TreeShape.block, TreeShape.last, hd.2.1, hd.2.2]
    rfl
  · obtain ⟨f, hf, hx⟩ := hval x
    refine ⟨f, ?_, hx⟩
    simpa only [h.bandNet_stateNetEquiv] using hf

open Classical in
/-- **An annulus as a part**: the band of a value on the annulus, its rim and shape read from the
outer circle, and the bent value of the state. -/
theorem IsAnnulusValue.exists_part {cU cL : ι} {x₀ : DrinfeldCenter C}
    {a : (Y cU : DrinfeldCenter C) ≅ x₀} {q : (Y cL : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {Q : Fin 3 → List K.Dart} {x : LinearMap.range (U.projector k Y r)} {c₀ : k}
    (hx : IsAnnulusValue r w U Y Γ cU cL a q Q x c₀) :
    ∃ (Rm : Type) (_ : Finite Rm) (S : BandShape C Rm ι) (j : Rm → K.Dart)
      (h : IsBandIn S U.toMap U.orientation U.base (U.colours Y) Γ j fun i => Sum.inr i)
      (hs : h.cutRim.IsCutSphere k C U.orientation U.base)
      (pair : Rm → Rm) (b₀ : Rm) (A C₀ C₁ : List Rm) (σ p : Rm → Rm) (d : Rm → ι)
      (hy : S.colour cU = Y cU) (hL : S.colour cL = Y cL),
      let z : ι → DrinfeldCenter C := fun i =>
        treeColour (leftDualColours (fun i => some (S.colour i)) i)
      IsSubdividedRim S pair b₀ (.leaf (.spike (.leaf .nil) .nil)) [A] [cU, cL]
        [C₀, A, C₁, (A.map pair).reverse] ∧
      [A.map j, C₀.map j, C₁.map j] = List.ofFn Q ∧
      U.toMap.vert (j b₀) ≠ U.toMap.vert (U.toMap.flip (j b₀)) ∧
      (∀ b, pair b ≠ b → U.toMap.flip (j b) = j (pair b)) ∧
      (∀ b, pair b = b → U.colours Y (U.toMap.face (U.toMap.flip (j b))) ≠ none) ∧
      (∀ b, pair b ≠ b → rimSign pair [A] (pair b) = !rimSign pair [A] b) ∧
      ([A] ++ (S.side cU).reverse :: [C₁]).Perm (rimPaths S [A] [cU, cL]) ∧
      IsTreePathShape { S with sign := rimSign pair [A] } pair
        (pathSides ([A] ++ (S.side cU).reverse :: [C₁])) b₀
        (.leaf (.spike (.leaf .nil) .nil)) σ p d ∧
      ((TreeShape.leaf (.spike (.leaf .nil) .nil)).leaves σ b₀).map d = [cU, cL] ∧
      ((TreeShape.spike (.leaf .nil) .nil).block σ
        (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) (σ b₀) :
          DrinfeldCenter C) = (z cL ⊗ 𝟙_ _) ⊗ 𝟙_ _ ∧
      ∃ φ : 𝟙_ (DrinfeldCenter C) ⟶ z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ 𝟙_ _),
        IsBandTreeValue k r w S pair b₀ (rimSign pair [A])
          (pathSides ([A] ++ (S.side cU).reverse :: [C₁])) (.leaf (.spike (.leaf .nil) .nil))
          (fun g θ => h.bandNet hs g θ r w
            (stateNetEquiv k U.toMap U.orientation U.base (U.colours Y) r x.1))
          (z cU ⊗ ((z cL ⊗ 𝟙_ _) ⊗ 𝟙_ _) : DrinfeldCenter C)
          ((DrinfeldCenter.forget C).map φ) ∧
        Pieces.bendEquiv k x₀ (x₀ᘁ : DrinfeldCenter C)
          (φ ≫ (((leafColourIso (S.colour cU : DrinfeldCenter C)).hom ≫
              (eqToIso hy ≪≫ a).hom) ⊗ₘ
            ((ρ_ (z cL ⊗ 𝟙_ _)).hom ≫ (ρ_ (z cL)).hom ≫
              (leafColourIso (S.colour cL : DrinfeldCenter C)).hom ≫ (eqToIso hL ≪≫ q).hom))) =
          c₀ • 𝟙 _ := by
  obtain ⟨Rm, _, S, j, h, hs, pair, b₀, A, C₀, C₁, hy, hL, hrim, hQ, hpair, hpair', f, hf, hc⟩ :=
    hx
  have : Nonempty ι := ⟨cU⟩
  have hsides : C₀ = (S.side cU).reverse ∧ C₁ = (S.side cL).reverse := by
    have hw := hrim.segWord
    rw [List.map_cons, List.map_cons, List.map_nil] at hw
    cases hw with
    | leaf hw =>
      generalize hg : [A, C₁, (A.map pair).reverse] = wr at hw
      generalize ha' : [A] = as at hw
      generalize hc' : [(S.side cL).reverse] = cr at hw
      cases hw with
      | spike ha hr =>
        cases ha with
        | leaf h₀ =>
          cases h₀
          cases hr
          simp only [List.cons_append, List.nil_append, List.append_nil, List.cons.injEq] at hg hc'
          exact ⟨rfl, hg.2.1.trans hc'.1.symm⟩
  obtain ⟨rfl, rfl⟩ := hsides
  have hperm : ([A] ++ (S.side cU).reverse :: [(S.side cL).reverse]).Perm
      (rimPaths S [A] [cU, cL]) := List.Perm.refl _
  obtain ⟨σ, p, d, hS, hd, -⟩ := hrim.exists_treePathShape_forall_perm
  refine ⟨Rm, ‹_›, S, j, h, hs, pair, b₀, A, _, _, σ, p, d, hy, hL, hrim, hQ,
    fun e => (j b₀).2.1 e, hpair, hpair', fun _ hb => hrim.rimSign_pair hb, hperm, hS _ hperm,
    hd, ?_, f, ?_, ?_⟩
  · simp only [TreeShape.leaves, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.cons.injEq, and_true] at hd
    simp only [TreeShape.block, hd.2]
    rfl
  · simp only [h.bandNet_stateNetEquiv]
    exact hf
  · refine Eq.trans (congrArg _ hc) ?_
    rw [map_smul, bendEquiv_coevaluation]

end Part

end ShortProofs.TuraevViroExtended

end
