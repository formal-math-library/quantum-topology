/-
The values of the two trees of pants inserted into a banded surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GlueRightValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.InsertionTubes

/-!
# The inserted trees with values

Pants with values, with an annulus and pants put in at their two legs, are three parts of a
surface with two banded circles.  The vector of the states of the parts has on every band along the
joined spines the tree value of the glued tree, and in the row of the colours of the four circles
it is the composite of the values times the value of the annulus and a scalar of the gluing.

## Main results

* `exists_value_insertion_leftTree`: **the inserted tree with the inner pants on the left.**
* `exists_value_insertion_rightTree`: **the inserted tree with the inner pants on the right.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (IsDisjointUnion)
open ShortProofs.TuraevViroExtended.Pieces
open _root_.TuraevViro _root_.TuraevViro.Excision _root_.TuraevViro.Surfaces
open PreAbstractSimplicialComplex Function
open scoped TensorProduct

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- A pairing at a colour written in another way. -/
private theorem castPairing_eq_eqToHom_comp {z₁ z₁' z₂ z₂' z₂'' : Center C}
    {x : DrinfeldCenter C} {e₁ : z₁ = z₁'} {e₂ : z₂ = z₂'} {e₂' : z₂'' = z₂'}
    (ez : z₂'' = z₂) {π : z₂' ⊗ z₁' ⟶ 𝟙_ (Center C)}
    {b : (z₂ : DrinfeldCenter C) ⟶ (xᘁ : DrinfeldCenter C)} {a : (z₁ : DrinfeldCenter C) ⟶ x}
    (h : castPairing e₁ e₂ π =
      (show z₂ ⊗ z₁ ⟶ 𝟙_ (Center C) from (b ⊗ₘ a) ≫ ε_ x (xᘁ : DrinfeldCenter C))) :
    castPairing e₁ e₂' π = (show z₂'' ⊗ z₁ ⟶ 𝟙_ (Center C) from
      ((eqToHom ez ≫ b) ⊗ₘ a) ≫ ε_ x (xᘁ : DrinfeldCenter C)) := by
  subst ez
  rw [eqToHom_refl]
  erw [Category.id_comp]
  exact h

variable {r : {r : TensorCat.SimpleClass C → k //
    ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
  {n na nb n₃ nW N : ℕ} {J ι ιa ιb ι₃ ιW : Type} [DecidableEq J] [Fintype J]
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (hI : IsBanded K P K₀ P₀ gA gR col nxt)
  {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j) (T : DiscClosure K P v)
  (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
    (bandMarked v gA gR mk ∅))
  (sh : J → LadderShape) (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
  {KW : PreAbstractSimplicialComplex (Fin nW)} {PW : Set (Fin 3 → Fin nW)} {vW : ιW → Fin nW}
  {Ka : PreAbstractSimplicialComplex (Fin na)} {Pa : Set (Fin 3 → Fin na)} {va : ιa → Fin na}
  {Kb : PreAbstractSimplicialComplex (Fin nb)} {Pb : Set (Fin 3 → Fin nb)} {vb : ιb → Fin nb}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
  {W : DiscClosure KW PW vW} {Ua : DiscClosure Ka Pa va} {Ub : DiscClosure Kb Pb vb}
  {U₃ : DiscClosure K₃ P₃ v₃} {a : Fin na → Fin nW} {b : Fin nb → Fin nW}
  {iW : Fin nW → Fin n} {i₃ : Fin n₃ → Fin n} {pa : ιa → ιW} {pb : ιb → ιW}
  {jW : ιW → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  {j₃ : ι₃ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
  {Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C}
  {π : ∀ j : J, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C)}
  {Γa : Set Ka.OrdEdge} {Γb : Set Kb.OrdEdge} {Γ₃ : Set K₃.OrdEdge}

open Classical in
/-- **The inserted tree with the inner pants on the left.** -/
theorem exists_value_insertion_leftTree [Finite ι] [Fintype ιa] [Fintype ιb] [Fintype ι₃]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    (hU : IsDisjointUnion U W U₃ iW i₃ jW j₃) (hW : IsDisjointUnion W Ua Ub a b pa pb)
    {jA jB : J} (hne : jA ≠ jB) (hall : ∀ j, j = jA ∨ j = jB)
    {y x x₀ L R : DrinfeldCenter C} {cU₃ cL₃ cR₃ : ι₃} {cUa cLa : ιa} {cUb cLb cRb : ιb}
    (haA : jW (pa cUa) = rimDisc jA true) (hbB : jW (pb cUb) = rimDisc jB true)
    (hcA : j₃ cR₃ = rimDisc jA false) (hcB : j₃ cL₃ = rimDisc jB false)
    (hrim : ∀ u, col u = jA → gA u ∈ Set.range (iW ∘ a) ∧ gR u ∈ Set.range i₃)
    (Ha : IsHangingCircle Ua.toMap Γa (Sum.inr cUa) (va cUa))
    (Hb : IsHangingCircle Ub.toMap Γb (Sum.inr cUb) (vb cUb))
    (HA : IsHangingCircle U₃.toMap Γ₃ (Sum.inr cR₃) (v₃ cR₃))
    (HB : IsHangingCircle U₃.toMap Γ₃ (Sum.inr cL₃) (v₃ cL₃))
    (hfa : IsFullSpine Ua.toMap (Set.range Sum.inl) Γa)
    (hfb : IsFullSpine Ub.toMap (Set.range Sum.inl) Γb)
    (hf₃ : IsFullSpine U₃.toMap (Set.range Sum.inl) Γ₃)
    (hsa : IsSphereSpine Ua.toMap (Set.range Sum.inl) Γa)
    (hsb : IsSphereSpine Ub.toMap (Set.range Sum.inl) Γb)
    (hs₃ : IsSphereSpine U₃.toMap (Set.range Sum.inl) Γ₃)
    {uU uL uR uI : ι} (huU : j₃ cU₃ = Sum.inl uU) (huL : jW (pb cLb) = Sum.inl uL)
    (huR : jW (pb cRb) = Sum.inl uR) (huI : jW (pa cLa) = Sum.inl uI)
    {a₃ : (Y (j₃ cU₃) : DrinfeldCenter C) ≅ y}
    {b₃ : (Y (j₃ cL₃) : DrinfeldCenter C) ≅ (xᘁ : DrinfeldCenter C)}
    {c₃ : (Y (j₃ cR₃) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {N₃ : ℕ} {Q₃ : Fin 5 → Fin (N₃ + 1) → K₃.Dart} (hN₃ : N₃ ≠ 0)
    {Φ₃ : LinearMap.range (U₃.projector k (Y ∘ j₃) r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ ((xᘁ : DrinfeldCenter C) ⊗ (x₀ᘁ : DrinfeldCenter C)))}
    (hΦ₃ : IsPantsValue r w U₃ (Y ∘ j₃) Γ₃ Q₃ cU₃ cL₃ cR₃ a₃ b₃ c₃ Φ₃)
    {aa : (Y (jW (pa cUa)) : DrinfeldCenter C) ≅ x₀}
    {qa : (Y (jW (pa cLa)) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {Qa : Fin 3 → List Ka.Dart}
    {xa : LinearMap.range (Ua.projector k (Y ∘ jW ∘ pa) r)} {c₀ : k}
    (hxa : IsAnnulusValue r w Ua (Y ∘ jW ∘ pa) Γa cUa cLa aa qa Qa xa c₀)
    {ab : (Y (jW (pb cUb)) : DrinfeldCenter C) ≅ x} {bb : (Y (jW (pb cLb)) : DrinfeldCenter C) ≅ L}
    {cb : (Y (jW (pb cRb)) : DrinfeldCenter C) ≅ R} {Nb : ℕ}
    {Qb : Fin 5 → Fin (Nb + 1) → Kb.Dart}
    {Φb : LinearMap.range (Ub.projector k (Y ∘ jW ∘ pb) r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ x ⊗ (L ⊗ R))}
    (hΦb : IsPantsValue r w Ub (Y ∘ jW ∘ pb) Γb Qb cUb cLb cRb ab bb cb Φb)
    (hπA : castPairing (congrArg Y haA) (congrArg Y hcA) (π jA) =
      (show Y (j₃ cR₃) ⊗ Y (jW (pa cUa)) ⟶ 𝟙_ (Center C) from
        (c₃.hom ⊗ₘ aa.hom) ≫ ε_ x₀ (x₀ᘁ : DrinfeldCenter C)))
    (hπB : castPairing (congrArg Y hbB) (congrArg Y hcB) (π jB) =
      (show Y (j₃ cL₃) ⊗ Y (jW (pb cUb)) ⟶ 𝟙_ (Center C) from
        (b₃.hom ⊗ₘ ab.hom) ≫ ε_ x (xᘁ : DrinfeldCenter C))) :
    ∃ (n₁ : ℕ) (ι₁ : Type) (K₁ : PreAbstractSimplicialComplex (Fin n₁))
      (P₁ : Set (Fin 3 → Fin n₁)) (v₁ : ι₁ → Fin n₁) (T₁ : DiscClosure K₁ P₁ v₁)
      (i : Fin n₁ → Fin n) (c : ι₁) (Γ₁ : Set K₁.OrdEdge) (Γ : Set K.OrdEdge),
      IsJoinedSpine T₁ Γ₁ i Ua Γa cUa (iW ∘ a) U₃ Γ₃ cR₃ i₃ ∧
      IsJoinedSpine T Γ id Ub Γb cUb (iW ∘ b) T₁ Γ₁ c i ∧
      i (v₁ c) = i₃ (v₃ cL₃) ∧
      (∀ x, T₁.toMap.face x = Sum.inr c →
        ∃ z, U₃.toMap.face z = Sum.inr cL₃ ∧ Prod.map i i x.1 = Prod.map i₃ i₃ z.1) ∧
      (∀ x z, U₃.toMap.face z = Sum.inr cL₃ → Prod.map i i x.1 = Prod.map i₃ i₃ z.1 →
        T₁.toMap.face x = Sum.inr c) ∧
      ∀ {Rm : Type} [Finite Rm] {κ : Type} [Fintype κ] {S : BandShape C Rm κ}
        {j : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι}
        (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y ∘ Sum.inl)) Γ j disc)
        (hs : h.cutRim.IsCutSphere k C T.orientation T.base),
        let Tr : TreeShape := .leaf
          (.spike (.spike (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)) .nil)
            (.spike (.spike (.spike (.leaf .nil) .nil) .nil) .nil))
        ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs Ps : List (List Rm))
          (cs : List κ) (σ p : Rm → Rm) (d : Rm → κ) (sgn : Rm → Bool) (i₀ i₁ i₂ i₃' : κ)
          (e₀ : S.colour i₀ = Y (j₃ cU₃)) (e₁ : S.colour i₁ = Y (jW (pb cLb)))
          (e₂ : S.colour i₂ = Y (jW (pb cRb))) (e₃ : S.colour i₃' = Y (jW (pa cLa)))
          (hz : (Tr.leaves σ b₀).map
              (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) =
            [i₀, i₁, i₂, i₃'].map fun i =>
              treeColour (leftDualColours (fun i => some (S.colour i)) i)),
          (j b₀).1 = Prod.map i₃ i₃ (Q₃ 4 0).1 ∧
          IsSubdividedRim S pair b₀ Tr arcs cs segs ∧ Ps.Perm (rimPaths S arcs cs) ∧
          IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀ Tr σ p d ∧
          (∀ a ∈ pathSides Ps, sgn a = false) ∧
          (Tr.leaves σ b₀).map d = cs ∧ cs = [i₀, i₁, i₂, i₃'] ∧
          cs.map disc = [Sum.inr uU, Sum.inr uL, Sum.inr uR, Sum.inr uI] ∧
          (∀ x, pair x ≠ x → T.toMap.flip (j x) = j (pair x)) ∧
          ∀ (x₃ : LinearMap.range (U₃.projector k (Y ∘ j₃) r))
            (xb : LinearMap.range (Ub.projector k (Y ∘ jW ∘ pb) r)),
          let z : Rm → Center C := fun b =>
            treeColour (leftDualColours (fun i => some (S.colour i)) (d b))
          ∃ G : 𝟙_ (DrinfeldCenter C) ⟶ (Tr.block σ z b₀ : DrinfeldCenter C),
            IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) Tr
              (fun g θ => h.bandFunctional hs g θ r.1 w (hI.insertion k r hmk T U sh o hsh Y π
                (hU.spaceUnion k Y (hW.spaceUnion k (Y ∘ jW) (xa.1 ⊗ₜ xb.1) ⊗ₜ x₃.1))))
              (Tr.block σ z b₀) ((DrinfeldCenter.forget C).map G) ∧
            G ≫ ((TreeShape.flatIso σ z Tr b₀).hom ≫ eqToHom (congrArg (listObj id) hz) :
                (Tr.block σ z b₀ : DrinfeldCenter C) ⟶ (listObj id ([i₀, i₁, i₂, i₃'].map fun i =>
                  treeColour (leftDualColours (fun i => some (S.colour i)) i)) :
                    DrinfeldCenter C)) ≫
                (((leafColourIso (S.colour i₀ : DrinfeldCenter C)).hom ≫
                    (eqToIso e₀ ≪≫ a₃).hom) ⊗ₘ
                  (((leafColourIso (S.colour i₁ : DrinfeldCenter C)).hom ≫
                      (eqToIso e₁ ≪≫ bb).hom) ⊗ₘ
                  (((leafColourIso (S.colour i₂ : DrinfeldCenter C)).hom ≫
                      (eqToIso e₂ ≪≫ cb).hom) ⊗ₘ
                  ((ρ_ _).hom ≫ (leafColourIso (S.colour i₃' : DrinfeldCenter C)).hom ≫
                    (eqToIso e₃ ≪≫ qa).hom)))) =
              ((w ^ (N₃ + ((Qa 1).length - 1)) *
                  PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
                (w ^ (N₃ + Nb) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
                c₀) •
                (Φ₃ x₃ ≫ y ◁ (Pieces.bendEquiv k x (L ⊗ R) (Φb xb) ▷ (x₀ᘁ : DrinfeldCenter C) ≫
                  (α_ L R (x₀ᘁ : DrinfeldCenter C)).hom)) := by
  obtain ⟨n₁, ι₁, _, K₁, P₁, v₁, T₁, i, c, Y₁, hY, L₁, Γ₁, Γ, hJ₁, hJ, hm, hside, hface, hLr,
    ⟨Rm₁, _, S₁, jT, hT, hsT, ΓA, jA', discA, hA, hsA, fA, f₃, ft, hflip, hlab₁, hiL, hmarkA,
      hmark₃, hval₁⟩, houter⟩ :=
    exists_tubes_insertion_two r hI hmk T U sh o hsh Y π hdim hr hU hW hne hall haA hbB hcA hcB
      hrim Ha Hb HA HB hfa hfb hf₃ hsa hsb hs₃
  refine ⟨n₁, ι₁, K₁, P₁, v₁, T₁, i, c, Γ₁, Γ, hJ₁, hJ, hm, hside, hface, ?_⟩
  intro Rm _ κ _ S j disc h hs Tr
  obtain ⟨i₀', -⟩ := h.exists_disc (Sum.inr uU) (Option.some_ne_none _)
  obtain ⟨Γ', j', disc', h', hs', g₁, g₂, gt, hflip', hlab, hdiscb, hdisc₁, hvalo⟩ :=
    houter h hs i₀'
  have : Nonempty κ := ⟨i₀'⟩
  have : Nonempty ι₁ := ⟨c⟩
  obtain ⟨iU, iR, bA, pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, i₀, i₁, i₂, i₃', e₀, e₁, e₂,
    e₃, hz, hdU, hdR, hbA, hb₀, hrim', hPs, hS, hsgn, hl, hcs, hdiscs, hpair, hval⟩ :=
    exists_value_leftTree hdim hr hw hfa hsa hfb hsb hf₃ hs₃ hJ₁.isFullSpine hJ₁.isSphereSpine
      hN₃ hΦ₃ hxa hΦb _ hπA hA hsA fA f₃ ft hT hsT hflip hiL (rfl : Sum.inr c = _) rfl
      (hY.trans (congrArg Y hcB.symm)) (castPairing (congrArg Y hbB) hY (π jB))
      (castPairing_eq_eqToHom_comp (hY.trans (congrArg Y hcB.symm)) hπB) h' hs' g₁ g₂ gt
  subst hcs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hdiscs
  have hvU : v uU = i (v₁ iU) := by
    have hp := marked_of_part hU.right cU₃
    rw [huU] at hp
    exact hp.trans (hmark₃ iU cU₃ hdU).symm
  have hvI : v uI = i (v₁ iR) := by
    have hp := marked_of_part hU.left (pa cLa)
    rw [huI, marked_of_part hW.left cLa] at hp
    exact hp.trans (hmarkA iR cLa hdR).symm
  have hvb : ∀ {e u}, jW (pb e) = Sum.inl u → v u = iW (b (vb e)) := fun {e u} he => by
    have hp := marked_of_part hU.left (pb e)
    rw [he, marked_of_part hW.right e] at hp
    exact hp
  refine ⟨pair, b₀, arcs, segs, Ps, _, σ, p, d, sgn, i₀, i₁, i₂, i₃', e₀, e₁, e₂, e₃, hz,
    (hlab b₀ _ hb₀).trans (hlab₁ bA _ hbA), hrim', hPs, hS, hsgn, hl, rfl, ?_,
    fun x hx => hflip' x _ (hpair x hx), fun x₃ xb => ?_⟩
  · simp only [List.map_cons, List.map_nil, hdisc₁ i₀ iU uU hdiscs.1 hvU,
      hdiscb i₁ cLb uL hdiscs.2.1 (hvb huL), hdiscb i₂ cRb uR hdiscs.2.2.1 (hvb huR),
      hdisc₁ i₃' iR uI hdiscs.2.2.2 hvI]
  obtain ⟨G, hG, hG'⟩ := hval x₃ xb ⟨_, hLr _ xa.2 _ x₃.2⟩ fun g θ => hval₁ g θ w xa.1 x₃.1
  refine ⟨G, ?_, hG'⟩
  simp only [hvalo]
  exact hG

open Classical in
/-- **The inserted tree with the inner pants on the right.** -/
theorem exists_value_insertion_rightTree [Finite ι] [Fintype ιa] [Fintype ιb] [Fintype ι₃]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    (hU : IsDisjointUnion U W U₃ iW i₃ jW j₃) (hW : IsDisjointUnion W Ua Ub a b pa pb)
    {jA jB : J} (hne : jA ≠ jB) (hall : ∀ j, j = jA ∨ j = jB)
    {y x x₀ L R : DrinfeldCenter C} {cU₃ cL₃ cR₃ : ι₃} {cUa cLa cRa : ιa} {cUb cLb : ιb}
    (haA : jW (pa cUa) = rimDisc jA true) (hbB : jW (pb cUb) = rimDisc jB true)
    (hcA : j₃ cR₃ = rimDisc jA false) (hcB : j₃ cL₃ = rimDisc jB false)
    (hrim : ∀ u, col u = jA → gA u ∈ Set.range (iW ∘ a) ∧ gR u ∈ Set.range i₃)
    (Ha : IsHangingCircle Ua.toMap Γa (Sum.inr cUa) (va cUa))
    (Hb : IsHangingCircle Ub.toMap Γb (Sum.inr cUb) (vb cUb))
    (HA : IsHangingCircle U₃.toMap Γ₃ (Sum.inr cR₃) (v₃ cR₃))
    (HB : IsHangingCircle U₃.toMap Γ₃ (Sum.inr cL₃) (v₃ cL₃))
    (hfa : IsFullSpine Ua.toMap (Set.range Sum.inl) Γa)
    (hfb : IsFullSpine Ub.toMap (Set.range Sum.inl) Γb)
    (hf₃ : IsFullSpine U₃.toMap (Set.range Sum.inl) Γ₃)
    (hsa : IsSphereSpine Ua.toMap (Set.range Sum.inl) Γa)
    (hsb : IsSphereSpine Ub.toMap (Set.range Sum.inl) Γb)
    (hs₃ : IsSphereSpine U₃.toMap (Set.range Sum.inl) Γ₃)
    {uU uI uL uR : ι} (huU : j₃ cU₃ = Sum.inl uU) (huI : jW (pb cLb) = Sum.inl uI)
    (huL : jW (pa cLa) = Sum.inl uL) (huR : jW (pa cRa) = Sum.inl uR)
    {a₃ : (Y (j₃ cU₃) : DrinfeldCenter C) ≅ y}
    {b₃ : (Y (j₃ cL₃) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {c₃ : (Y (j₃ cR₃) : DrinfeldCenter C) ≅ (xᘁ : DrinfeldCenter C)}
    {N₃ : ℕ} {Q₃ : Fin 5 → Fin (N₃ + 1) → K₃.Dart} (hN₃ : N₃ ≠ 0)
    {Φ₃ : LinearMap.range (U₃.projector k (Y ∘ j₃) r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ ((x₀ᘁ : DrinfeldCenter C) ⊗ (xᘁ : DrinfeldCenter C)))}
    (hΦ₃ : IsPantsValue r w U₃ (Y ∘ j₃) Γ₃ Q₃ cU₃ cL₃ cR₃ a₃ b₃ c₃ Φ₃)
    {aa : (Y (jW (pa cUa)) : DrinfeldCenter C) ≅ x} {ba : (Y (jW (pa cLa)) : DrinfeldCenter C) ≅ L}
    {ca : (Y (jW (pa cRa)) : DrinfeldCenter C) ≅ R} {Na : ℕ}
    {Qa : Fin 5 → Fin (Na + 1) → Ka.Dart}
    {Φa : LinearMap.range (Ua.projector k (Y ∘ jW ∘ pa) r) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ x ⊗ (L ⊗ R))}
    (hΦa : IsPantsValue r w Ua (Y ∘ jW ∘ pa) Γa Qa cUa cLa cRa aa ba ca Φa)
    {ab : (Y (jW (pb cUb)) : DrinfeldCenter C) ≅ x₀}
    {qb : (Y (jW (pb cLb)) : DrinfeldCenter C) ≅ (x₀ᘁ : DrinfeldCenter C)}
    {Qb : Fin 3 → List Kb.Dart}
    {xb : LinearMap.range (Ub.projector k (Y ∘ jW ∘ pb) r)} {c₀ : k}
    (hxb : IsAnnulusValue r w Ub (Y ∘ jW ∘ pb) Γb cUb cLb ab qb Qb xb c₀)
    (hπA : castPairing (congrArg Y haA) (congrArg Y hcA) (π jA) =
      (show Y (j₃ cR₃) ⊗ Y (jW (pa cUa)) ⟶ 𝟙_ (Center C) from
        (c₃.hom ⊗ₘ aa.hom) ≫ ε_ x (xᘁ : DrinfeldCenter C)))
    (hπB : castPairing (congrArg Y hbB) (congrArg Y hcB) (π jB) =
      (show Y (j₃ cL₃) ⊗ Y (jW (pb cUb)) ⟶ 𝟙_ (Center C) from
        (b₃.hom ⊗ₘ ab.hom) ≫ ε_ x₀ (x₀ᘁ : DrinfeldCenter C))) :
    ∃ (n₁ : ℕ) (ι₁ : Type) (K₁ : PreAbstractSimplicialComplex (Fin n₁))
      (P₁ : Set (Fin 3 → Fin n₁)) (v₁ : ι₁ → Fin n₁) (T₁ : DiscClosure K₁ P₁ v₁)
      (i : Fin n₁ → Fin n) (c : ι₁) (Γ₁ : Set K₁.OrdEdge) (Γ : Set K.OrdEdge),
      IsJoinedSpine T₁ Γ₁ i Ua Γa cUa (iW ∘ a) U₃ Γ₃ cR₃ i₃ ∧
      IsJoinedSpine T Γ id Ub Γb cUb (iW ∘ b) T₁ Γ₁ c i ∧
      i (v₁ c) = i₃ (v₃ cL₃) ∧
      (∀ x, T₁.toMap.face x = Sum.inr c →
        ∃ z, U₃.toMap.face z = Sum.inr cL₃ ∧ Prod.map i i x.1 = Prod.map i₃ i₃ z.1) ∧
      (∀ x z, U₃.toMap.face z = Sum.inr cL₃ → Prod.map i i x.1 = Prod.map i₃ i₃ z.1 →
        T₁.toMap.face x = Sum.inr c) ∧
      ∀ {Rm : Type} [Finite Rm] {κ : Type} [Fintype κ] {S : BandShape C Rm κ}
        {j : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι}
        (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y ∘ Sum.inl)) Γ j disc)
        (hs : h.cutRim.IsCutSphere k C T.orientation T.base),
        let Tr : TreeShape := .leaf (.spike (.spike (.spike (.leaf .nil) .nil) .nil)
          (.spike (.spike (.spike (.leaf .nil) (.spike (.leaf .nil) .nil)) .nil) .nil))
        ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs Ps : List (List Rm))
          (cs : List κ) (σ p : Rm → Rm) (d : Rm → κ) (sgn : Rm → Bool) (i₀ i₁ i₂ i₃' : κ)
          (e₀ : S.colour i₀ = Y (j₃ cU₃)) (e₁ : S.colour i₁ = Y (jW (pb cLb)))
          (e₂ : S.colour i₂ = Y (jW (pa cLa))) (e₃ : S.colour i₃' = Y (jW (pa cRa)))
          (hz : (Tr.leaves σ b₀).map
              (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) =
            [i₀, i₁, i₂, i₃'].map fun i =>
              treeColour (leftDualColours (fun i => some (S.colour i)) i)),
          (j b₀).1 = Prod.map i₃ i₃ (Q₃ 4 0).1 ∧
          IsSubdividedRim S pair b₀ Tr arcs cs segs ∧ Ps.Perm (rimPaths S arcs cs) ∧
          IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀ Tr σ p d ∧
          (∀ a ∈ pathSides Ps, sgn a = false) ∧
          (Tr.leaves σ b₀).map d = cs ∧ cs = [i₀, i₁, i₂, i₃'] ∧
          cs.map disc = [Sum.inr uU, Sum.inr uI, Sum.inr uL, Sum.inr uR] ∧
          (∀ x, pair x ≠ x → T.toMap.flip (j x) = j (pair x)) ∧
          ∀ (x₃ : LinearMap.range (U₃.projector k (Y ∘ j₃) r))
            (xa : LinearMap.range (Ua.projector k (Y ∘ jW ∘ pa) r)),
          let z : Rm → Center C := fun b =>
            treeColour (leftDualColours (fun i => some (S.colour i)) (d b))
          ∃ G : 𝟙_ (DrinfeldCenter C) ⟶ (Tr.block σ z b₀ : DrinfeldCenter C),
            IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) Tr
              (fun g θ => h.bandFunctional hs g θ r.1 w (hI.insertion k r hmk T U sh o hsh Y π
                (hU.spaceUnion k Y (hW.spaceUnion k (Y ∘ jW) (xa.1 ⊗ₜ xb.1) ⊗ₜ x₃.1))))
              (Tr.block σ z b₀) ((DrinfeldCenter.forget C).map G) ∧
            G ≫ ((TreeShape.flatIso σ z Tr b₀).hom ≫ eqToHom (congrArg (listObj id) hz) :
                (Tr.block σ z b₀ : DrinfeldCenter C) ⟶ (listObj id ([i₀, i₁, i₂, i₃'].map fun i =>
                  treeColour (leftDualColours (fun i => some (S.colour i)) i)) :
                    DrinfeldCenter C)) ≫
                (((leafColourIso (S.colour i₀ : DrinfeldCenter C)).hom ≫
                    (eqToIso e₀ ≪≫ a₃).hom) ⊗ₘ
                  (((leafColourIso (S.colour i₁ : DrinfeldCenter C)).hom ≫
                      (eqToIso e₁ ≪≫ qb).hom) ⊗ₘ
                  (((leafColourIso (S.colour i₂ : DrinfeldCenter C)).hom ≫
                      (eqToIso e₂ ≪≫ ba).hom) ⊗ₘ
                  ((ρ_ _).hom ≫ (leafColourIso (S.colour i₃' : DrinfeldCenter C)).hom ≫
                    (eqToIso e₃ ≪≫ ca).hom)))) =
              ((w ^ (N₃ + Na) * PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) *
                (w ^ (N₃ + ((Qb 1).length - 1)) *
                  PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) * c₀) •
                (Φ₃ x₃ ≫ y ◁ ((x₀ᘁ : DrinfeldCenter C) ◁
                  Pieces.bendEquiv k x (L ⊗ R) (Φa xa))) := by
  obtain ⟨n₁, ι₁, _, K₁, P₁, v₁, T₁, i, c, Y₁, hY, L₁, Γ₁, Γ, hJ₁, hJ, hm, hside, hface, hLr,
    ⟨Rm₁, _, S₁, jT, hT, hsT, ΓA, jA', discA, hA, hsA, fA, f₃, ft, hflip, hlab₁, hiL, hmarkA,
      hmark₃, hval₁⟩, houter⟩ :=
    exists_tubes_insertion_two r hI hmk T U sh o hsh Y π hdim hr hU hW hne hall haA hbB hcA hcB
      hrim Ha Hb HA HB hfa hfb hf₃ hsa hsb hs₃
  refine ⟨n₁, ι₁, K₁, P₁, v₁, T₁, i, c, Γ₁, Γ, hJ₁, hJ, hm, hside, hface, ?_⟩
  intro Rm _ κ _ S j disc h hs Tr
  obtain ⟨i₀', -⟩ := h.exists_disc (Sum.inr uU) (Option.some_ne_none _)
  obtain ⟨Γ', j', disc', h', hs', g₁, g₂, gt, hflip', hlab, hdiscb, hdisc₁, hvalo⟩ :=
    houter h hs i₀'
  have : Nonempty κ := ⟨i₀'⟩
  have : Nonempty ι₁ := ⟨c⟩
  obtain ⟨iU, iM, iR, bA, pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, i₀, i₁, i₂, i₃', e₀, e₁,
    e₂, e₃, hz, hdU, hdM, hdR, hbA, hb₀, hrim', hPs, hS, hsgn, hl, hcs, hdiscs, hpair, hval⟩ :=
    exists_value_rightTree hdim hr hw hfa hsa hfb hsb hf₃ hs₃ hJ₁.isFullSpine hJ₁.isSphereSpine
      hN₃ hΦ₃ hΦa hxb _ hπA hA hsA fA f₃ ft hT hsT hflip hiL (rfl : Sum.inr c = _) rfl
      (hY.trans (congrArg Y hcB.symm)) (castPairing (congrArg Y hbB) hY (π jB))
      (castPairing_eq_eqToHom_comp (hY.trans (congrArg Y hcB.symm)) hπB) h' hs' g₁ g₂ gt
  subst hcs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hdiscs
  have hvU : v uU = i (v₁ iU) := by
    have hp := marked_of_part hU.right cU₃
    rw [huU] at hp
    exact hp.trans (hmark₃ iU cU₃ hdU).symm
  have hva : ∀ {e u iX}, jW (pa e) = Sum.inl u → (discA iX).1 = Sum.inl (Sum.inr e) →
      v u = i (v₁ iX) := fun {e u iX} he hd => by
    have hp := marked_of_part hU.left (pa e)
    rw [he, marked_of_part hW.left e] at hp
    exact hp.trans (hmarkA iX e hd).symm
  have hvI : v uI = iW (b (vb cLb)) := by
    have hp := marked_of_part hU.left (pb cLb)
    rw [huI, marked_of_part hW.right cLb] at hp
    exact hp
  refine ⟨pair, b₀, arcs, segs, Ps, _, σ, p, d, sgn, i₀, i₁, i₂, i₃', e₀, e₁, e₂, e₃, hz,
    (hlab b₀ _ hb₀).trans (hlab₁ bA _ hbA), hrim', hPs, hS, hsgn, hl, rfl, ?_,
    fun x hx => hflip' x _ (hpair x hx), fun x₃ xa => ?_⟩
  · simp only [List.map_cons, List.map_nil, hdisc₁ i₀ iU uU hdiscs.1 hvU,
      hdiscb i₁ cLb uI hdiscs.2.1 hvI, hdisc₁ i₂ iM uL hdiscs.2.2.1 (hva huL hdM),
      hdisc₁ i₃' iR uR hdiscs.2.2.2 (hva huR hdR)]
  obtain ⟨G, hG, hG'⟩ := hval x₃ xa ⟨_, hLr _ xa.2 _ x₃.2⟩ fun g θ => hval₁ g θ w xa.1 x₃.1
  refine ⟨G, ?_, hG'⟩
  simp only [hvalo]
  exact hG

end ShortProofs.TuraevViroExtended

end
