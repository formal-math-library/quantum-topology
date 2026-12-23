import Canon.Lemmas.MainEquivalence.Isogeny.GlobalPartMaps
import Canon.Lemmas.MainEquivalence.Isogeny.NodeMaps
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.StartLifts

/-!
# Lifts of chains from their parts

A chain on a curve for the second group of an isogeny, over a field, comes from a chain of the first
group if its part after the first modification and the chain of its first and last bundle do so and
the two lifts agree on the last bundle.

## Main results

* `MainEquivalence.exists_startLift_of_parts`: the lift of the first bundle.
* `MainEquivalence.exists_curveChain_of_parts`: the lift of the chain.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke
  ModuleOperation
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.MainEquivalence (isogenyHom)

namespace MainEquivalence

/-- A map of chains is an isomorphism if its operation and its map of algebras are. -/
theorem isIso_of_isIso_operation {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [GrpObj G] {A B : GlobalChain.{u, w} X G} (m : A ⟶ B)
    (ho : IsIso (GlobalChain.Hom.operation m)) (hm : IsIso (GlobalChain.Hom.map m)) : IsIso m := by
  obtain ⟨g, ⟨hg, hg', h⟩, -⟩ := GlobalChain.existsUnique_factor m (GlobalChain.Hom.id A)
    (inv (GlobalChain.Hom.operation m)) (inv (GlobalChain.Hom.map m)) (IsIso.hom_inv_id _)
    (IsIso.hom_inv_id _)
  refine ⟨g, h, (GlobalChain.existsUnique_factor m m (𝟙 _) (𝟙 _) (Category.comp_id _)
    (Category.comp_id _)).unique ⟨?_, ?_, ?_⟩ ⟨rfl, rfl, Category.comp_id m⟩⟩
  · exact (congrArg (· ≫ GlobalChain.Hom.operation m) hg).trans (IsIso.inv_hom_id _)
  · exact (congrArg (· ≫ GlobalChain.Hom.map m) hg').trans (IsIso.inv_hom_id _)
  · exact (Category.assoc m g m).symm.trans ((congrArg (· ≫ m) h).trans (Category.id_comp m))

/-- A node of a chain without modification lies below the one of a part that reaches the start. -/
theorem le_lift_of_start_le {ρ σ α β : ModuleOperation.{w + 1}} {o : ρ ⟶ σ} {N : GlobalNode σ}
    (h : (GlobalCut.start ρ).1 ≤ N.lift o) (hA : α = ρ) (hR : β = σ) {t : α ⟶ β}
    (ht : t = eqToHom hA ≫ o ≫ eqToHom hR.symm) {m : GlobalCut α} (hm : m.1.inputs = ∅) :
    m.1 ≤ (N.lift (eqToHom hR)).lift t := by
  subst hA hR
  obtain rfl : t = o := ht.trans (by simp)
  rw [eq_start_of_inputs_eq_empty m hm]
  exact h.trans (GlobalNode.lift_monotone t (GlobalNode.lift_id N).ge)

section Start

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A : GlobalChain.{u, w} X (hopfGroup k H₂)} {R Q V : GlobalChain.{u, w} X (hopfGroup k H₁)}
  {T : InducedGlobalBundles φ R} {T' : InducedGlobalBundles φ Q} {U : InducedGlobalBundles φ V}
  {t : GlobalChain.Hom A T.chain} {w : GlobalChain.Hom A T'.chain} {f : GlobalChain.Hom R V}
  {g : GlobalChain.Hom Q V}

/-- The maps of induced bundles along two maps of chains that agree after parts. -/
theorem along_comp_restrict_eq (h : t.comp (T.map U f) = w.comp (T'.map U g))
    {N : GlobalNode V.operation} {n : GlobalNode R.operation} {c : GlobalNode Q.operation}
    (hn : n ≤ N.lift f.operation) (hc : c ≤ N.lift g.operation) {a : GlobalNode A.operation}
    (ht : a ≤ n.lift t.operation) (hw : a ≤ c.lift w.operation) :
    (f.torsor N).hom ≫ (R.restrict hn).hom ≫ (T.along n).hom ≫ (t.torsor n).hom ≫
        (A.restrict ht).hom =
      (g.torsor N).hom ≫ (Q.restrict hc).hom ≫ (T'.along c).hom ≫ (w.torsor c).hom ≫
        (A.restrict hw).hom := by
  have key {R : GlobalChain.{u, w} X (hopfGroup k H₁)} {T : InducedGlobalBundles φ R}
      {t : GlobalChain.Hom A T.chain} {f : GlobalChain.Hom R V} {n : GlobalNode R.operation}
      (hn : n ≤ N.lift f.operation) (ht : a ≤ n.lift t.operation)
      (h : a ≤ N.lift (t.comp (T.map U f)).operation) :
      (f.torsor N).hom ≫ (R.restrict hn).hom ≫ (T.along n).hom ≫ (t.torsor n).hom ≫
        (A.restrict ht).hom = (U.along N).hom ≫ ((t.comp (T.map U f)).torsor N).hom ≫
          (A.restrict h).hom := by
    have h₁ := T.restrict_along hn
    have h₂ := InducedGlobalBundles.along_mapTorsor T U f N
    have h₃ := t.naturality hn
    rw [reassoc_of% h₁, ← reassoc_of% h₂, reassoc_of% h₃, A.restrict_trans]
    refine congrArg ((U.along N).hom ≫ ·) ?_
    exact ((GlobalChain.comp_restrict _ _ _).trans (Category.assoc _ _ _)).symm
  have h₁ : a ≤ N.lift (t.comp (T.map U f)).operation :=
    (ht.trans (GlobalNode.lift_monotone _ hn)).trans (GlobalNode.lift_comp _ _ _).ge
  have h₂ : a ≤ N.lift (w.comp (T'.map U g)).operation := h ▸ h₁
  rw [key hn ht h₁, key hc hw h₂, globalTorsor_comp_restrict h N h₁ h₂]

end Start

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.Smooth k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Parts

variable {A : GlobalChain.{u, w} X (hopfGroup k H₂)} {R Q V : GlobalChain.{u, w} X (hopfGroup k H₁)}
  {T : InducedGlobalBundles φ R} {T' : InducedGlobalBundles φ Q} {U : InducedGlobalBundles φ V}
  {t : GlobalChain.Hom A T.chain} {w : GlobalChain.Hom A T'.chain} {f : GlobalChain.Hom R V}
  {g : GlobalChain.Hom Q V}

/-- **The first bundle of a chain over a field lifts** along a map of groups, compatibly with a part
of the chain, if another part with this bundle does and the two agree off all labels. -/
theorem exists_startLift_of_parts (hφ : IsIntegralHom (isogenyHom φ).left) (hK : IsField R.algebra)
    (hw : IsIso w.map) (hfm : IsIso f.map) (h : t.comp (T.map U f) = w.comp (T'.map U g))
    (hf : Function.Surjective (labelMap f.operation))
    (hg : Function.Surjective (labelMap g.operation)) {n : GlobalNode R.operation}
    {c : GlobalNode Q.operation} (hn : c.lift w.operation ≤ n.lift t.operation) :
    ∃ (S : SchemeTorsor (hopfGroup k H₁) ((c.lift w.operation).domain A.points))
      (x : n.domain R.points ⟶ (c.lift w.operation).domain A.points)
      (s : MapOver x (R.torsor n) S) (v : TorsorMapAlong φ S (A.torsor (c.lift w.operation))),
      s.hom ≫ v.hom = (T.along n).hom ≫ (t.torsor n).hom ≫ (A.restrict hn).hom := by
  let N := wholeNode V.operation
  have hf₁ : n ≤ N.lift f.operation := (le_wholeNode n).trans (lift_wholeNode_le hf).2
  have hg₁ : c ≤ N.lift g.operation := (le_wholeNode c).trans (lift_wholeNode_le hg).2
  have := isIso_liftDomain w.operation w.map w.points_eq c
  have := isIso_liftDomain f.operation f.map f.points_eq N
  have := isIso_torsor_hom (A := R) (B := V) f N
  obtain ⟨S, s, v, hs⟩ := exists_along_of_isIso (T'.along c) (w.torsor c)
  let L := GlobalChain.liftDomain f.operation f.map f.points_eq N
  let b := (f.torsor N).lift (MapOver.idMap (R.torsor (N.lift f.operation)) rfl) (inv L)
    (IsIso.inv_hom_id L)
  have hb : b.hom ≫ (f.torsor N).hom = 𝟙 _ := MapOver.lift_hom_fst _ _ _ _
  have hb' : (f.torsor N).hom ≫ b.hom = 𝟙 _ := (cancel_mono (f.torsor N).hom).1 (by
    rw [Category.assoc, hb, Category.comp_id, Category.id_comp])
  let m := ((b.comp (g.torsor N)).comp (Q.restrict hg₁)).comp s
  have hm : m.hom ≫ v.hom = (R.restrict hf₁).hom ≫ (T.along n).hom ≫
      ((t.torsor n).comp (A.restrict hn)).hom := by
    refine (cancel_epi (f.torsor N).hom).1 (Eq.trans ?_ (along_comp_restrict_eq h hf₁ hg₁ hn
      le_rfl).symm)
    change (f.torsor N).hom ≫ (((b.hom ≫ (g.torsor N).hom) ≫ (Q.restrict hg₁).hom) ≫ s.hom) ≫
      v.hom = _
    rw [A.restrict_refl, Category.comp_id, ← hs]
    simp only [Category.assoc]
    rw [reassoc_of% hb']
  have hx := base_eq_of_along (m := m) (p := v) (q := T.along (N.lift f.operation))
    (n := (T.restrict hf₁).comp ((t.torsor n).comp (A.restrict hn))) (hm.trans (by
      have h₁ := T.restrict_along hf₁
      rw [reassoc_of% h₁]
      rfl))
  obtain ⟨a, -, ha⟩ := exists_mapOver_of_node hφ hK hf₁ (R.restrict hf₁) (T.along n) v
    ((t.torsor n).comp (A.restrict hn)) m hx.symm hm
  exact ⟨S, _, a, v, ha⟩

end Parts

variable {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ} {N : GlobalNode σ}
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H₂)} {Q V : GlobalChain.{u, u + 1} X (hopfGroup k H₁)}

/-- **A chain over a field lifts along a map of groups** if its part after the first step and the
chain of its first and last bundle do, compatibly. -/
theorem exists_curveChain_of_parts (hφ : IsIntegralHom (isogenyHom φ).left) (ho : IsNodeExtension o)
    (hN : IsLeastOverStart o N) (hA : A.operation = ρ) (hK : IsField A.algebra)
    -- the part after the first step
    (R : (curveFibre X (hopfGroup k H₁) σ).obj) (t : A ⟶ (globalChainFunctor φ X).obj R.1)
    (ht : IsIso (GlobalChain.Hom.map t))
    (ht' : GlobalChain.Hom.operation t = eqToHom hA ≫ o ≫ eqToHom (operation_eq R).symm)
    -- the first and the last bundle
    (w : A ⟶ (globalChainFunctor φ X).obj Q) (hw : IsIso (GlobalChain.Hom.map w))
    (hw' : ((GlobalCut.start Q.operation).lift (GlobalChain.Hom.operation w)).1.inputs = ∅)
    -- the last bundle
    (f : R.1 ⟶ V) (hf : IsIso (GlobalChain.Hom.map f))
    (hf' : Function.Surjective (labelMap (GlobalChain.Hom.operation f))) (g : Q ⟶ V)
    (hg : IsIso (GlobalChain.Hom.map g))
    (hg' : Function.Surjective (labelMap (GlobalChain.Hom.operation g)))
    (h : t ≫ (globalChainFunctor φ X).map f = w ≫ (globalChainFunctor φ X).map g) :
    ∃ (P : GlobalChain.{u, u + 1} X (hopfGroup k H₁)) (hP : P.operation = ρ) (c : P ⟶ Q)
      (χ : A ⟶ (globalChainFunctor φ X).obj P),
      GlobalChain.Hom.operation χ = eqToHom (hA.trans hP.symm) ∧ IsIso (GlobalChain.Hom.map χ) ∧
        χ ≫ (globalChainFunctor φ X).map c = w := by
  let c₀ := GlobalCut.start Q.operation
  let m := c₀.lift (GlobalChain.Hom.operation w)
  have hle : m.1 ≤ (nodeAt R N).lift (GlobalChain.Hom.operation t) :=
    le_lift_of_start_le hN.start_le hA (operation_eq R) ht' hw'
  have hK₁ : IsField R.1.algebra := (CommAlgCat.algEquivOfIso
    (asIso (GlobalChain.Hom.map t))).symm.toMulEquiv.isField hK
  have hK₂ : IsField Q.algebra := (CommAlgCat.algEquivOfIso
    (asIso (GlobalChain.Hom.map w))).symm.toMulEquiv.isField hK
  obtain ⟨S, x, s, v, hs⟩ := exists_startLift_of_parts (T := inducedGlobal φ R.1)
    (T' := inducedGlobal φ Q) (U := inducedGlobal φ V) (t := t) (w := w) (f := f) (g := g) hφ hK₁ hw
    hf h hf' hg' (n := nodeAt R N) (c := c₀.1) hle
  obtain ⟨P, hP, p, χ, hχo, hχm, hχ⟩ := exists_chain_of_startLift ho hN hA R t ht ht' (m := m.1) hw'
    m.2 hle s v hs
  have : IsIso χ := isIso_of_isIso_operation χ
    ((congrArg IsIso hχo).mpr (eqToIso (hA.trans hP.symm)).isIso_hom) hχm
  have : _root_.IsReduced Q.algebra :=
    let _ := hK₂.toField
    inferInstance
  obtain ⟨c, hc, -⟩ := InducedGlobalBundles.exists_map_eq_of_part (T := inducedGlobal φ P)
    (S := inducedGlobal φ Q) (S' := inducedGlobal φ V) (t := g) (g := inv χ ≫ w) hg' hφ
    (c := p ≫ f) (((globalChainFunctor φ X).map_comp p f).trans ((cancel_epi χ).1 (by
      rw [reassoc_of% hχ, h]
      exact (IsIso.hom_inv_id_assoc χ _).symm.trans
        (congrArg (χ ≫ ·) (Category.assoc _ _ _).symm))))
  exact ⟨P, hP, c, χ, hχo, hχm, (congrArg (χ ≫ ·) hc).trans (IsIso.hom_inv_id_assoc χ w)⟩

end MainEquivalence
