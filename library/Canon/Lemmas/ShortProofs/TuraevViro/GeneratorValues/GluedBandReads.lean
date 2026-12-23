/-
The functionals of a band on a glued surface as functionals of graphs on a tube.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandMap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandPullback
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PlanBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SumMap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.UnionNet
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.UnionNetRelabel

/-!
# Bands on glued surfaces

A band of a glued surface whose spine misses the erased edges between the merged triangles has a
band of the same shape on the surface with a tube.  On the map of the gluing its functional is
that of the tube on coloured graphs; when the two circles lie on the two parts of a disjoint
union, that of the tube over two graphs side by side.

## Main results

* `stateNetEquiv_spaceUnion_sum`: a union of states is two graphs side by side on the sum.
* `exists_band_tube`: the band on the surface with the tube.
* `exists_band_tube_union`: **the tube between two parts.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (CellEmbedding IsDisjointUnion)
open _root_.TuraevViro _root_.TuraevViro.Excision PreAbstractSimplicialComplex
open scoped TensorProduct

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

section Union

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F : Type t} [Finite D₁] [Finite D₂] [Finite D]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {ι₁ : CellEmbedding M₁ o₁ base₁.1 M o base.1} {ι₂ : CellEmbedding M₂ o₂ base₂.1 M o base.1}
  (h : CellEmbedding.IsUnion ι₁ ι₂) {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  {Y : F → Option (Center C)}

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- States side by side on a union are graphs side by side on the sum, renamed. -/
theorem stateNetEquiv_spaceUnion_sum (hY₁ : ∀ f, Y₁ f = Y (ι₁.face f))
    (hY₂ : ∀ f, Y₂ f = Y (ι₂.face f))
    (hZ : ∀ f, Sum.elim Y₁ Y₂ f = Y ((unionRelabel h).face f))
    (x : extendedStateSpace k C M₁ o₁ base₁ Y₁) (y : extendedStateSpace k C M₂ o₂ base₂ Y₂) :
    stateNetEquiv k M o base Y r (CellEmbedding.spaceUnion h k hY₁ hY₂ (x ⊗ₜ y)) =
      relabelNet (unionRelabel h) (Z := leftDualColours (Sum.elim Y₁ Y₂)) (Z' := leftDualColours Y)
        (fun f => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C) from y).map
          fun Z => (ᘁZ : DrinfeldCenter C)) (hZ f)) (unionRelabel_orientation h)
        (unionRelabel_base h) k
        (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
          (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k
          (stateNetEquiv k M₁ o₁ base₁ Y₁ r x) (stateNetEquiv k M₂ o₂ base₂ Y₂ r y)) := by
  refine (stateNetEquiv_spaceUnion h hY₁ hY₂ r x y).trans ?_
  suffices H : ∀ (Z : F₁ ⊕ F₂ → Option (Center C))
      (_ : Z = Sum.elim (leftDualColours Y₁) (leftDualColours Y₂))
      (h₁ : ∀ f, leftDualColours Y₁ f = Z (Sum.inl f))
      (h₂ : ∀ f, leftDualColours Y₂ f = Z (Sum.inr f))
      (hZ' : ∀ f, Z f = leftDualColours Y ((unionRelabel h).face f)),
      netUnion h (leftDualColours_part hY₁) (leftDualColours_part hY₂) k
          (stateNetEquiv k M₁ o₁ base₁ Y₁ r x) (stateNetEquiv k M₂ o₂ base₂ Y₂ r y) =
        relabelNet (unionRelabel h) hZ' (unionRelabel_orientation h) (unionRelabel_base h) k
          (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1) (Y := Z) h₁ h₂ k
            (stateNetEquiv k M₁ o₁ base₁ Y₁ r x) (stateNetEquiv k M₂ o₂ base₂ Y₂ r y)) from
    H _ (funext (by rintro (f | f) <;> rfl)) _ _ _
  rintro _ rfl h₁ h₂ hZ'
  exact (relabelNet_netUnion h k _ _ hZ' _ _).symm

end Union

section Gluing

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  {n₀ n : ℕ} {ι₀ ι α J : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {word : J → List α} {L : List α}
  {Pl : MergePlan word L} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {a b : ι₀}
  {j : ι → ι₀} {emb : α → K.Dart} {cell : J → K.OrdTriangle} {ιD : K₀.Dart ⊕ Bool → K.Dart}
  {keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι}
  {em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}
  {Rm : Type} [Finite Rm] {κ : Type*} [Fintype κ] {S : BandShape C Rm κ} {Γ : Set K.OrdEdge}
  {jT : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- **A band of the glued surface on the surface with the tube.** -/
theorem exists_band_tube (hT : IsBandGluing Pl U T a b j emb cell ιD keep em)
    (hsp : Pl.spokes ≠ []) (Y₀ : ι₀ → Center C)
    (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) Γ jT disc)
    (hs : h.cutRim.IsCutSphere k C T.orientation T.base)
    (hΓ : ∀ p ∈ Pl.spokes, T.toMap.edge (emb p.1) ∉ Γ)
    (π : Y₀ b ⊗ Y₀ a ⟶ 𝟙_ (Center C)) :
    ∃ (Γ' : Set (K₀.OrdEdge ⊕ PUnit.{1})) (j' : Rm → K₀.Dart ⊕ Bool)
      (disc' : κ → {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b})
      (h' : IsBandIn S (tubeMap U.toMap U.base hT.ne)
        (tubeOrientation U.base U.orientation hT.ne) (tubeBase U.toMap U.base hT.ne)
        (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) Γ' j' disc')
      (hs' : h'.cutRim.IsCutSphere k C _ _),
      (∀ e, e ∈ Γ' ↔ em e ∈ Γ) ∧ (∀ i, ιD (j' i) = jT i) ∧ (∀ i, keep (disc' i) = disc i) ∧
        ∀ g θ w (x : U.space k Y₀),
          h.bandFunctional hs g θ r.1 w (hT.bandMap k hsp Y₀ r π x) =
            h'.bandNet hs' g θ r w (tubeNet U.orientation hT.ne (U.colours Y₀) k rfl rfl π r
              (stateNetEquiv k U.toMap U.orientation U.base (U.colours Y₀) r x)) := by
  obtain ⟨Γ', j', disc', h', hs', hΓ', hj, hdisc, T₁, hT₁, hval⟩ :=
    exists_band_merged (r := r) h hs hT.isBand (fun _ _ => rfl) hΓ hsp hT.isMerged
      (tubeOrientation U.base U.orientation hT.ne) hT.orientation_eq
      (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) (if_pos rfl) (hT.colours_keep Y₀)
  refine ⟨Γ', j', disc', h', hs', hΓ', hj, hdisc, fun g θ w x => ?_⟩
  have hM : T₁.toLinearMap = (hT.mergeEquiv k hsp Y₀ r).toLinearMap := by
    refine discLabelIncl_hom_ext k _ _ _ _ fun l y => ?_
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c ψ =>
      simp only [map_smul, LinearEquiv.coe_coe]
      exact congrArg (c • ·) ((hT₁ l ψ).trans ((MergePlan.exists_mergeEquiv k r (base := T.base)
        (Y := T.colours (Y₀ ∘ j)) (base' := tubeBase U.toMap U.base hT.ne) hT.isBand hsp
        hT.isMerged hT.orientation_eq (fun _ _ => rfl) (if_pos rfl)
        (hT.colours_keep Y₀)).choose_spec.2 l ψ).symm)
    | add y y' hy hy' => simp only [map_add, hy, hy']
  refine (LinearMap.congr_fun (hval g θ w) _).symm.trans ?_
  rw [hM]
  simp only [LinearMap.comp_apply, IsBandGluing.bandMap, tubeNet, IsBandIn.bandNet,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

variable {n₁ n₂ : ℕ} {ι₁ ι₂ : Type} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂} {U₁ : DiscClosure K₁ P₁ v₁}
  {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n₀} {i₂ : Fin n₂ → Fin n₀} {j₁ : ι₁ → ι₀}
  {j₂ : ι₂ → ι₀} {a₁ : ι₁} {b₂ : ι₂}
  {keep₂ : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr (j₂ b₂)} → K.OrdTriangle ⊕ ι}

/-- **A band of two parts glued along a circle on the tube between the two parts.** -/
theorem exists_band_tube_union (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hT : IsBandGluing Pl U T (j₁ a₁) (j₂ b₂) j emb cell ιD keep₂ em) (hsp : Pl.spokes ≠ [])
    (hU : IsDisjointUnion U U₁ U₂ i₁ i₂ j₁ j₂) (Y₀ : ι₀ → Center C)
    (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) Γ jT disc)
    (hs : h.cutRim.IsCutSphere k C T.orientation T.base) (b₀ : Rm)
    (hΓ : ∀ p ∈ Pl.spokes, T.toMap.edge (emb p.1) ∉ Γ)
    (π : Y₀ (j₂ b₂) ⊗ Y₀ (j₁ a₁) ⟶ 𝟙_ (Center C)) :
    ∃ (Γ' : Set ((K₁.OrdEdge ⊕ K₂.OrdEdge) ⊕ PUnit.{1}))
      (j' : Rm → (K₁.Dart ⊕ K₂.Dart) ⊕ Bool)
      (disc' : κ → {f : (K₁.OrdTriangle ⊕ ι₁) ⊕ (K₂.OrdTriangle ⊕ ι₂) //
        f ≠ Sum.inr (Sum.inr b₂)})
      (h' : IsBandIn S (tubeMap (sumMap U₁.toMap U₂.toMap) ⟨sumBase U₁.base.1 U₂.base.1,
          face_sumBase U₁.base.2 U₂.base.2⟩
          (Sum.inl_ne_inr (a := Sum.inr a₁) (b := Sum.inr b₂)))
        (tubeOrientation _ (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr)
        (tubeBase _ _ Sum.inl_ne_inr)
        (tubeColours (Sum.inl (Sum.inr a₁)) (Sum.inr (Sum.inr b₂))
          (Sum.elim (U₁.colours (Y₀ ∘ j₁)) (U₂.colours (Y₀ ∘ j₂)))) Γ' j' disc')
      (hs' : h'.cutRim.IsCutSphere k C _ _),
      (∀ z : (K₁.Dart ⊕ K₂.Dart) ⊕ Bool,
        Sum.map (Sum.map U₁.toMap.edge U₂.toMap.edge) (fun _ => PUnit.unit) z ∈ Γ' ↔
          T.toMap.edge (ιD (Sum.map (Sum.elim hU.left.mapDart hU.right.mapDart) id z)) ∈ Γ) ∧
        (∀ i, ιD (Sum.map (Sum.elim hU.left.mapDart hU.right.mapDart) id (j' i)) = jT i) ∧
        ∀ g θ w (x : U₁.space k (Y₀ ∘ j₁)) (y : U₂.space k (Y₀ ∘ j₂)),
          h.bandFunctional hs g θ r.1 w (hT.bandMap k hsp Y₀ r π (hU.spaceUnion k Y₀ (x ⊗ₜ y))) =
            h'.bandNet hs' g θ r w
              (tubeNet (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr
                (Sum.elim (U₁.colours (Y₀ ∘ j₁)) (U₂.colours (Y₀ ∘ j₂))) k rfl rfl π r
                (netUnion (isUnion_sumMap U₁.orientation U₂.orientation U₁.base.1 U₂.base.1)
                  (Y := leftDualColours (Sum.elim (U₁.colours (Y₀ ∘ j₁)) (U₂.colours (Y₀ ∘ j₂))))
                  (fun _ => rfl) (fun _ => rfl) k
                  (stateNetEquiv k U₁.toMap U₁.orientation U₁.base (U₁.colours (Y₀ ∘ j₁)) r x)
                  (stateNetEquiv k U₂.toMap U₂.orientation U₂.base (U₂.colours (Y₀ ∘ j₂)) r y))) := by
  obtain ⟨Γ₁, jU, discU, hU', hsU, hΓ₁, hj₁, -, hval⟩ :=
    exists_band_tube (k := k) r hT hsp Y₀ h hs hΓ π
  have hne : U.toMap.vert (U.base.1 (Sum.inr (j₁ a₁))) ≠
      U.toMap.vert (U.base.1 (Sum.inr (j₂ b₂))) := fun e =>
    hU.disjoint _ _ (((congrArg U.toMap.vert (hU.left.embedding.map_base (Sum.inr a₁))).trans
      e).trans (congrArg U.toMap.vert (hU.right.embedding.map_base (Sum.inr b₂))).symm)
  have hv : ∀ z, (tubeMap U.toMap U.base hT.ne).vert z ≠
      (tubeMap U.toMap U.base hT.ne).vert ((tubeMap U.toMap U.base hT.ne).flip z) := by
    rintro (d | (_ | _))
    exacts [d.2.1, hne, hne.symm]
  have hY : ∀ f, Sum.elim (U₁.colours (Y₀ ∘ j₁)) (U₂.colours (Y₀ ∘ j₂)) f =
      U.colours Y₀ ((unionRelabel hU.isUnion_embedding).face f) := by
    rintro (f | f)
    exacts [hU.left.colours_eq Y₀ f, hU.right.colours_eq Y₀ f]
  obtain ⟨Γ', j', disc', h', hs', hΓ', hj', hval'⟩ := hU'.exists_pullback_tube
    (base := ⟨sumBase U₁.base.1 U₂.base.1, face_sumBase U₁.base.2 U₂.base.2⟩)
    (unionRelabel hU.isUnion_embedding) r hr hY (unionRelabel_orientation hU.isUnion_embedding)
    (unionRelabel_base hU.isUnion_embedding)
    (Sum.inl_ne_inr (a := Sum.inr a₁) (b := Sum.inr b₂)) hT.ne
    (hU.left.embedding.map_base (Sum.inr a₁)) (hU.right.embedding.map_base (Sum.inr b₂))
    rfl rfl rfl rfl π hsU (hv (jU b₀))
  refine ⟨Γ', j', disc', h', hs', fun z => ?_, fun i => ?_, fun g θ w x y => ?_⟩
  · refine (hΓ' z).trans ((hΓ₁ _).trans (Iff.of_eq ?_))
    rw [hT.isMerged.edge_apply]
    rfl
  · exact (congrArg ιD (hj' i)).trans (hj₁ i)
  refine (hval g θ w _).trans (Eq.trans ?_ (hval' g θ w _))
  exact congrArg (fun u => hU'.bandNet hsU g θ r w (tubeNet _ hT.ne _ k rfl rfl π r u))
    (stateNetEquiv_spaceUnion_sum hU.isUnion_embedding r (hU.left.colours_eq Y₀)
      (hU.right.colours_eq Y₀) hY x y)

end Gluing

end ShortProofs.TuraevViroExtended

end
