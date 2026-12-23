import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.CurveDescent
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepChains
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TransportCalculus
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootedDescent
import Canon.Lemmas.MainEquivalence.Isogeny.CurveLifts
import Canon.Lemmas.MainEquivalence.Isogeny.LastParts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OuterFields
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections

/-!
# Chains on the curve with a lift of their last bundle are seen at fields

Chains of modifications on the curve over reduced algebras come from algebras of finite type, and so
do those with a given part after the first colour that acts.  Splitting off one colour after the
other shows this for the chains with a given last bundle.  So the chains with a lift of their last
bundle come from algebras of finite type, and a crystal on them that vanishes over extensions of all
points over fields is zero.

## Main results

* `MainEquivalence.exists_descended_curveSlice`: chains with a given part descend.
* `MainEquivalence.exists_descended_lastSlice`: so do those with a given last part.
* `MainEquivalence.exists_descended_curveLifts`: so do those with a lift of their last bundle.
* `MainEquivalence.isSeenAtFields_curveLifts_toLastPart`: they are seen at fields.
-/

universe u

open CategoryTheory Opposite LanglandsStatement LanglandsSpectral AlgebraicGeometry
  LanglandsTheory.Hecke ClassicalLanglands HopfAlgebra ModuleOperation SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (fiberProductSnd)

noncomputable section

namespace MainEquivalence

/-- An arrow to a value of a composite that is given in two steps. -/
theorem comp_map_comp_hom_app {A B D : Type*} [Category* A] [Category* B] [Category* D] {T : A ⥤ B}
    {U : B ⥤ D} {S : A ⥤ D} (e : T ⋙ U ≅ S) {v : D} {a a' : A} {b : B} {m : b ⟶ T.obj a}
    {n : v ⟶ U.obj b} {q : b ⟶ T.obj a'} {s : a' ⟶ a} {x : v ⟶ S.obj a}
    (h : n ≫ U.map m = x ≫ e.inv.app a) (h' : q ≫ T.map s = m) :
    (n ≫ U.map q ≫ e.hom.app a') ≫ S.map s = x := by
  subst h'
  have := e.hom.naturality s
  simp only [Functor.comp_map, Functor.map_comp] at h this
  rw [Category.assoc, Category.assoc, ← this, ← (Iso.eq_comp_inv (e.app a)).1 h]
  simp

section Slices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}

/-- **Chains with roots with a given part with one cut descend** to algebras of finite type if
those without roots do. -/
theorem exists_descended_rootedSlice [Subsingleton (GlobalCut σ)] {v : (rootedCurveFibre L σ).obj}
    (h : ∀ x : (sliceTotal (curveTransport X (hopfGroup k H) o) ((forgetCurveRoots L σ).obj v)).obj,
      IsReduced x.1.1.algebra → ∃ w : (sliceTotal (curveTransport X (hopfGroup k H) o)
        ((forgetCurveRoots L σ).obj v)).obj, Nonempty (w ⟶ x) ∧
          Algebra.FiniteType k w.1.1.algebra ∧ IsReduced w.1.1.algebra)
    (x : (sliceTotal (rootedCurveTransport L o) v).obj)
    (hx : IsReduced ((rootedCurveFibre L ρ).p.obj x.1)) :
    ∃ w : (sliceTotal (rootedCurveTransport L o) v).obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k ((rootedCurveFibre L ρ).p.obj w.1) := by
  let y := (toRootedTarget o).obj x.1
  obtain ⟨w, ⟨φ⟩, hw, -⟩ := h ⟨y.fst, (forgetCurveRoots L σ).map x.2 ≫ y.iso.inv⟩ hx
  obtain ⟨z, l, g, hz, hg⟩ := exists_fiberProduct_hom y φ.1 x.2 w.2
    ((Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv y.iso).1 φ.2))
  -- the cuts other than that of the part
  have : Finite (GlobalNode ρ) := Finite.of_injective (fun n => (n.inputs, n.punctured))
    fun a b h => GlobalNode.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {D : GlobalCut ρ // D ≠ (GlobalCut.start σ).lift o}
  let cut (i : Fin n) : GlobalCut ρ := (e.symm i).1
  have hcut : Function.Injective cut := fun i j h => e.symm.injective (Subtype.ext h)
  have hrange (D : GlobalCut ρ) : D ∈ Set.range cut ↔ D ≠ (GlobalCut.start σ).lift o :=
    ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).2,
      fun h => ⟨e ⟨D, h⟩, congrArg Subtype.val (e.symm_apply_apply ⟨D, h⟩)⟩⟩
  -- their roots descend with the chain and its part
  let P := fiberProductSnd (curveTransport X (hopfGroup k H) o)
    ((forgetCurveRoots L σ).comp (BasedFunctor.id (curveFibre X (hopfGroup k H) σ).toBasedCategory))
  let Q := (rootedTarget o L).elementsProj (P.toFunctor ⋙ coyoneda.obj (op v))
  let R (i : Fin n) := (curveRootFamily (L := L) o cut).root i x.1
  let R' (i : Fin n) : RootAt ((cutLine (L := L) o cut i).pullback Q)
      (⟨y, x.2⟩ : (sliceTotal P v).obj) :=
    ⟨(R i).root, (R i).invertible, (R i).square, (R i).square_surjective⟩
  let s : (show (sliceTotal P v).obj from ⟨z, l⟩) ⟶ (show (sliceTotal P v).obj from ⟨y, x.2⟩) :=
    CategoryOfElements.homMk _ _ g hg
  obtain ⟨a, ψ, ha, h⟩ := exists_descended_roots R' s (by
    change Algebra.FiniteType k ((curveFibre X (hopfGroup k H) ρ).p.obj z.fst)
    rw [hz]
    exact hw)
  choose S u hu using h
  let S' (i : Fin n) : RootAt (cutLine (L := L) o cut i) a.1 :=
    ⟨(S i).root, (S i).invertible, (S i).square, (S i).square_surjective⟩
  have hS (i : Fin n) : ∃ t : (S' i).point ⟶ (R i).point, t.point = ψ.1 := by
    obtain ⟨t, ht, -⟩ := exists_squareRootPoint_hom (P := (S' i).point) (Q := (R i).point) ψ.1
      (u i).root (fun r z => hu i ▸ (u i).root_smul r z) fun z z' => hu i ▸ (u i).map_square z z'
    exact ⟨t, ht⟩
  choose t ht using hS
  obtain ⟨b, q, ν, -, hq, huniv⟩ :=
    isFiniteAt_curveRootFamily (GlobalCut.start σ) o cut hcut hrange a.1 S'
  obtain ⟨m, ⟨hm, -⟩, -⟩ := huniv x.1 hx ψ.1 t ht
  refine ⟨⟨b, a.2 ≫ q.snd⟩, ⟨CategoryOfElements.homMk _ _ m ?_⟩,
    RingHom.finiteType_algebraMap.1 ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (a.2 ≫ ·.snd) hm).trans ψ.2)
  · exact (congrArg RingHom.FiniteType (AlgHom.comp_algebraMap _)).mp
      (hq.finiteType.comp (RingHom.finiteType_algebraMap.2 ha))

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {N : GlobalNode σ}

/-- **Chains over a node extension with a given part descend** to reduced algebras of finite
type. -/
theorem exists_descended_stepSlice (hH : IsReductive k H) (ho : IsNodeExtension o)
    (hN : IsLeastOverStart o N) {v : (curveFibre X (hopfGroup k H) σ).obj}
    (hv : Algebra.FiniteType k v.1.algebra) (hv' : IsReduced v.1.algebra)
    (x : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj) (hx : IsReduced x.1.1.algebra) :
    ∃ w : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k w.1.1.algebra ∧ IsReduced w.1.1.algebra :=
  (isUniversallyLeftAdjointable_stepSliceMap_and_descended hH hN.inputs_eq_empty hN.start_le
    (fun _ y y' e _ h => existsUnique_hom_of_isPush_stepModification ho _ _ y y' e h)
    (fun v A hA M => exists_stepModification_of_chains (v := v) hN.inputs_eq_empty hN.start_le
      (fun b _ S s => exists_chain_over_node ho hN b S s) A hA M) v hv hv').2 x hx

/-- **Chains with a given last part descend** to reduced algebras of finite type. -/
theorem exists_descended_lastSlice (hH : IsReductive k H) (ρ : ModuleOperation.{u + 1})
    {f : ρ ⟶ lastPart ρ} (hf : f = toLastPart ρ)
    {v : (curveFibre X (hopfGroup k H) (lastPart ρ)).obj}
    (hv : Algebra.FiniteType k v.1.algebra) (hv' : IsReduced v.1.algebra)
    (x : (sliceTotal (curveTransport X (hopfGroup k H) f) v).obj) (hx : IsReduced x.1.1.algebra) :
    ∃ w : (sliceTotal (curveTransport X (hopfGroup k H) f) v).obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k w.1.1.algebra ∧ IsReduced w.1.1.algebra := by
  induction n : (actingInputs ρ).ncard using Nat.strong_induction_on generalizing ρ with
  | _ n ih =>
    rcases (actingInputs ρ).eq_empty_or_nonempty with he | hne
    · subst hf
      exact exists_descended_stepSlice hH (isNodeExtension_toLastPart ρ
        (he ▸ Set.subsingleton_empty)) (isLeastOverStart_reachedNode ρ) hv hv' x hx
    · obtain ⟨c, hc, hmin⟩ := exists_first_acting hne
      obtain rfl : f = toLater c hc hmin ≫ toLastPart (later c hc) :=
        hf.trans (InfinityCat.Operation.Hom.ext (eraseFirst_laterHom c hc hmin).symm
          (Category.id_comp _).symm)
      let T := curveTransport X (hopfGroup k H) (toLater c hc hmin)
      let U := curveTransport X (hopfGroup k H) (toLastPart (later c hc))
      let e : (T.comp U).toFunctor ≅ (curveTransport X (hopfGroup k H)
          (toLater c hc hmin ≫ toLastPart (later c hc))).toFunctor :=
        transportCompIso (curveBase X (hopfGroup k H)) curveBase_exists_lift
          curveBase_existsUnique_factor _ _
      have hx' : IsReduced ((curveFibre X (hopfGroup k H) (later c hc)).p.obj (T.obj x.1)) :=
        (T.w_obj x.1).symm ▸ hx
      obtain ⟨b, ⟨φ⟩, hb, hb'⟩ := ih _ (n ▸ Set.ncard_lt_ncard (actingInputs_later_ssubset c hc))
        (later c hc) rfl hv hv' ⟨T.obj x.1, x.2 ≫ e.inv.app x.1⟩ hx' rfl
      obtain ⟨w, ⟨ψ⟩, hw, hw'⟩ := exists_descended_stepSlice hH (isNodeExtension_toLater c hc hmin)
        (isLeastOverStart_firstNode c hc hmin) hb hb' ⟨x.1, φ.1⟩ hx
      exact ⟨⟨w.1, b.2 ≫ U.map w.2 ≫ e.hom.app w.1⟩,
        ⟨CategoryOfElements.homMk _ _ ψ.1 (comp_map_comp_hom_app e φ.2 ψ.2)⟩, hw, hw'⟩

/-- **Chains with roots over a node extension with a given part descend** to algebras of finite
type. -/
theorem exists_descended_curveSlice (hH : IsReductive k H) (ho : IsNodeExtension o)
    (hN : IsLeastOverStart o N) [Subsingleton (GlobalCut σ)] {v : (rootedCurveFibre L σ).obj}
    (hv : Algebra.FiniteType k ((rootedCurveFibre L σ).p.obj v))
    (hv' : IsReduced ((rootedCurveFibre L σ).p.obj v))
    (x : (sliceTotal (rootedCurveTransport L o) v).obj)
    (hx : IsReduced ((rootedCurveFibre L ρ).p.obj x.1)) :
    ∃ w : (sliceTotal (rootedCurveTransport L o) v).obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k ((rootedCurveFibre L ρ).p.obj w.1) :=
  exists_descended_rootedSlice (exists_descended_stepSlice hH ho hN hv hv') x hx

end Slices

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ : ModuleOperation.{u + 1}}

/-- **Chains on the curve with a lift of their last bundle descend** to algebras of finite type. -/
theorem exists_descended_curveLifts (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    (b : (curveLifts i (toLastPart ρ)).obj)
    (hb : IsReduced ((curveLifts i (toLastPart ρ)).p.obj b)) :
    ∃ a : (curveLifts i (toLastPart ρ)).obj, Nonempty (a ⟶ b) ∧
      Algebra.FiniteType k ((curveLifts i (toLastPart ρ)).p.obj a) := by
  have hb' : IsReduced ((rootedCurveFibre L₁ (lastPart ρ)).p.obj b.snd) := by
    rw [b.base_eq]
    exact hb
  have hσ := SatakeTheory.ModuleFibre.isIdle_identityOperation ρ.tgt
  have := hσ.subsingleton_globalCut
  obtain ⟨d, ⟨m⟩, hd, hd'⟩ := exists_descended_rootedCurveFibre (GlobalCut.start (lastPart ρ))
    (exists_descended_curveFibre_of_no_acting hH₁ hσ) b.snd hb'
  let x : (sliceTotal (rootedCurveTransport L₂ (toLastPart ρ))
      ((curveFibreMap i (lastPart ρ)).obj d)).obj :=
    ⟨b.fst, (curveFibreMap i (lastPart ρ)).map m ≫ b.iso.inv⟩
  obtain ⟨w, ⟨n⟩, hw⟩ := exists_descended_rootedSlice
    (v := (curveFibreMap i (lastPart ρ)).obj d) (exists_descended_lastSlice hH₂ ρ rfl hd hd') x hb
  obtain ⟨a, -, g, ha, -⟩ := exists_fiberProduct_hom b n.1 m w.2
    ((Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv b.iso).1 n.2))
  refine ⟨a, ⟨g⟩, ?_⟩
  change Algebra.FiniteType k ((rootedCurveFibre L₂ ρ).p.obj a.fst)
  rw [ha]
  exact hw

/-- **Chains on the curve with a lift of their last bundle are seen at fields.** -/
theorem isSeenAtFields_curveLifts_toLastPart (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    (ρ : ModuleOperation.{u + 1}) : IsSeenAtFields (curveLifts i (toLastPart ρ)) :=
  isSeenAtFields_of_exists_hom (exists_descended_curveLifts i hH₁ hH₂)

end MainEquivalence

end
