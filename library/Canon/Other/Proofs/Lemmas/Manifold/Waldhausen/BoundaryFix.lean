import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SmoothEdge
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceMatch
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SurfaceTrack
import Canon.Other.Proofs.Manifold.Isotopy
import Canon.Other.Proofs.Manifold.ThreeManifold.Peripheral

/-!
# Inner homeomorphisms of a side fix the path classes of the edge up to isotopy

A map that acts on the group of a path connected space as an inner automorphism comes with a
natural family of path classes. When the edge of a compact side is π₁-injective and malnormal, the
classes at the points of the edge lie in the edge, so they are the tracks of an isotopy of the
edge, which the collar carries over the side. Undoing it leaves a homeomorphism that fixes the
path classes of the edge.

## Main results

* `Canon.exists_isNaturalFamily_of_inner`
* `Canon.IsNaturalFamily.exists_lift`
* `Canon.Chartwise.IsCompactSide.exists_fixesPathClasses_of_inner`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

/-- A map of a path connected space that acts on the group as an inner automorphism has a natural
family of path classes. -/
theorem exists_isNaturalFamily_of_inner [PathConnectedSpace X] {f : C(X, X)} {x : X}
    (hf : InducesOnFundamentalGroup f (MonoidHom.id (FundamentalGroup X x))) :
    ∃ η, IsNaturalFamily f η := by
  obtain ⟨p, hp⟩ := hf
  let P := Path.Homotopic.Quotient.mk p
  have key : ∀ a : Path.Homotopic.Quotient x x, a.trans P.symm = P.symm.trans (a.map f) :=
    fun a => by
      have h : a = P.symm.trans ((a.map f).trans P) := hp a
      conv_lhs => rw [h]
      simp [Path.Homotopic.Quotient.trans_assoc]
  let γ : ∀ y, Path.Homotopic.Quotient x y := fun y =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  refine ⟨fun y => (γ y).symm.trans (P.symm.trans ((γ y).map f)), fun y z δ => ?_⟩
  show δ.trans ((γ z).symm.trans (P.symm.trans ((γ z).map f))) =
    ((γ y).symm.trans (P.symm.trans ((γ y).map f))).trans (δ.map f)
  have h := key ((γ y).trans (δ.trans (γ z).symm))
  rw [quotient_map_trans, quotient_map_trans, quotient_map_symm] at h
  have h' := congrArg (fun r => (γ y).symm.trans (r.trans ((γ z).map f))) h
  simp only [Path.Homotopic.Quotient.trans_assoc] at h' ⊢
  simpa [← Path.Homotopic.Quotient.trans_assoc (γ y).symm (γ y)] using h'

/-- A natural family whose classes at the points of an injective part come from the part gives a
natural family on the part. -/
theorem IsNaturalFamily.exists_lift {i : C(A, X)} {f : C(X, X)}
    (hi : ∀ a b, Injective fun γ : Path.Homotopic.Quotient a b => γ.map i) {g : A ≃ₜ A}
    (hg : ∀ a, i (g a) = f (i a)) {η : ∀ y, Path.Homotopic.Quotient y (f y)}
    (hη : IsNaturalFamily f η)
    (hmal : ∀ (a b : A) (γ : Path.Homotopic.Quotient (i a) (i b)),
      (∀ β : Path.Homotopic.Quotient a a, ∃ α : Path.Homotopic.Quotient b b,
        (β.map i).trans γ = γ.trans (α.map i)) →
      (∀ α : Path.Homotopic.Quotient b b, ∃ β : Path.Homotopic.Quotient a a,
        (β.map i).trans γ = γ.trans (α.map i)) →
      ∃ δ : Path.Homotopic.Quotient a b, δ.map i = γ) :
    ∃ δ : ∀ a, Path.Homotopic.Quotient a ((g : C(A, A)) a),
      IsNaturalFamily (g : C(A, A)) δ ∧ ∀ a, (δ a).map i = (η (i a)).cast rfl (hg a) := by
  have hnat : ∀ a b (β : Path.Homotopic.Quotient a b),
      (β.map i).trans ((η (i b)).cast rfl (hg b)) =
        ((η (i a)).cast rfl (hg a)).trans ((β.map (g : C(A, A))).map i) := fun a b β => by
    induction β using Path.Homotopic.Quotient.ind with | mk p => ?_
    obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective (η (i a))
    obtain ⟨s, hs⟩ := Path.Homotopic.Quotient.mk_surjective (η (i b))
    have h := hη (i a) (i b) (Path.Homotopic.Quotient.mk (p.map i.continuous))
    rw [← hr, ← hs] at h ⊢
    obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1
      (h : Path.Homotopic.Quotient.mk ((p.map i.continuous).trans s) =
        Path.Homotopic.Quotient.mk (r.trans ((p.map i.continuous).map f.continuous)))
    rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast]
    refine Path.Homotopic.Quotient.eq.2 ⟨(F.cast rfl rfl).pathCast rfl (hg b) |>.cast ?_ ?_⟩
    · ext t
      simp [Path.trans_apply]
    · ext t
      simp [Path.trans_apply, hg]
  choose δ hδ using fun a => hmal a (g a) ((η (i a)).cast rfl (hg a))
    (fun β => ⟨β.map (g : C(A, A)), hnat a a β⟩) fun α => by
      obtain ⟨β, rfl⟩ := (bijective_quotient_map_of_isClopen_range (j := (g : C(A, A)))
        g.isEmbedding (by simp [g.surjective.range_eq, isClopen_univ]) a a).2 α
      exact ⟨β, hnat a a β⟩
  refine ⟨δ, fun a b β => hi _ _ ?_, hδ⟩
  show (β.trans (δ b)).map i = ((δ a).trans (β.map (g : C(A, A)))).map i
  rw [quotient_map_trans, quotient_map_trans, hδ, hδ, hnat a b β]

/-- Cancelling classes at both ends, when the ends of one of the sides are moved along
equalities. -/
theorem eq_cast_of_trans_eq {x y u v u' v' : X} (hu : u = u') (hv : v = v')
    {γ : Path.Homotopic.Quotient x y} {a : Path.Homotopic.Quotient x u'}
    {b : Path.Homotopic.Quotient y v'} {q : Path.Homotopic.Quotient u v}
    {q' : Path.Homotopic.Quotient u' v'}
    (h : γ.trans (b.cast rfl hv) = (a.cast rfl hu).trans q) (h' : γ.trans b = a.trans q') :
    q = q'.cast hu hv := by
  subst hu hv
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h ⊢
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h
  have := congrArg (fun r => a.symm.trans r) (h.symm.trans h')
  simpa [← Path.Homotopic.Quotient.trans_assoc] using this

namespace Chartwise

/-- A homeomorphism of a compact side that acts on the group as an inner automorphism is isotopic
to one that fixes the path classes of the edge, when the edge is π₁-injective, has no sphere
components and is malnormal. -/
theorem IsCompactSide.exists_fixesPathClasses_of_inner {P : Type} [TopologicalSpace P] [T2Space P]
    [SigmaCompactSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    (o : ManifoldOrientation (𝓡 3) P) {h : P → ℝ} (hh : IsCompactSide h)
    [PathConnectedSpace {x // 0 ≤ h x}] (hinj : IsPi1Injective {x : {x // 0 ≤ h x} | h x = 0})
    (hns : ∀ x, h x = 0 →
      IsEmpty (connectedComponentIn {y | h y = 0} x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hmal : ∀ (a b : {z // h z = 0})
      (γ : Path.Homotopic.Quotient (edgeIncl h a) (edgeIncl h b)),
      (∀ β : Path.Homotopic.Quotient a a, ∃ α : Path.Homotopic.Quotient b b,
        (β.map (edgeIncl h)).trans γ = γ.trans (α.map (edgeIncl h))) →
      (∀ α : Path.Homotopic.Quotient b b, ∃ β : Path.Homotopic.Quotient a a,
        (β.map (edgeIncl h)).trans γ = γ.trans (α.map (edgeIncl h))) →
      ∃ δ : Path.Homotopic.Quotient a b, δ.map (edgeIncl h) = γ)
    (f : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}) {x₀ : {x // 0 ≤ h x}}
    (hf : InducesOnFundamentalGroup (f : C({x // 0 ≤ h x}, {x // 0 ≤ h x}))
      (MonoidHom.id (FundamentalGroup {x // 0 ≤ h x} x₀))) :
    ∃ f' : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, AreIsotopic f f' ∧
      FixesPathClasses {x : {x // 0 ≤ h x} | h x = 0}
        (f' : C({x // 0 ≤ h x}, {x // 0 ≤ h x})) := by
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  let S : Set {x // 0 ≤ h x} := {x | h x = 0}
  have : SecondCountableTopology P :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) P
  have : SecondCountableTopology {x // 0 ≤ h x} := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨cs, hM, -, hbd, -⟩ := hh.exists_sideManifold
  have hfS : ∀ x, h (f x).1 = 0 ↔ h x.1 = 0 := fun x => by
    show f x ∈ S ↔ x ∈ S
    rw [show S = manifoldBoundary 3 {x // 0 ≤ h x} from hbd.symm]
    conv_lhs => rw [← image_manifoldBoundary (n := 3) f]
    exact f.injective.mem_set_image
  obtain ⟨c, hc, hc0⟩ : ∃ c : S × Ico (0 : ℝ) 1 → {x // 0 ≤ h x}, IsOpenEmbedding c ∧
      ∀ x, c (x, ⟨0, left_mem_Ico.2 one_pos⟩) = x := by
    rw [show S = manifoldBoundary 3 {x // 0 ≤ h x} from hbd.symm]
    obtain ⟨c, hc, hc0, -⟩ := (isTopologicalManifoldWithBoundary_of_chartedSpace :
      IsTopologicalManifoldWithBoundary 3 {x // 0 ≤ h x}).exists_boundaryCollar
    exact ⟨c, hc, hc0⟩
  obtain ⟨g, -, hgz, ⟨m⟩⟩ := hh.exists_levelModel o
  let e : m.surface.carrier ≃ₜ {x // h x = 0} :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hgz))
  let es : m.surface.carrier ≃ₜ S := e.trans
    { toFun := fun x => ⟨edgeIncl h x, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let fA : {x // h x = 0} ≃ₜ {x // h x = 0} :=
    { toFun := fun x => ⟨(f (edgeIncl h x)).1, (hfS _).2 x.2⟩
      invFun := fun x => ⟨(f.symm (edgeIncl h x)).1, (hfS _).1 (by
        show h (f (f.symm (edgeIncl h x))).1 = 0
        rw [f.apply_symm_apply]
        exact x.2)⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (f.symm_apply_apply (edgeIncl h x)) :)
      right_inv := fun x => Subtype.ext (congrArg Subtype.val (f.apply_symm_apply (edgeIncl h x)) :)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let fm : m.surface.carrier ≃ₜ m.surface.carrier := (e.trans fA).trans e.symm
  let ec : C(m.surface.carrier, {x // h x = 0}) := e
  let esc : C(m.surface.carrier, S) := es
  let i : C(m.surface.carrier, {x // 0 ≤ h x}) := (edgeIncl h).comp e
  have hfm : ∀ s, i (fm s) = f (i s) := fun s => by
    show edgeIncl h (e (e.symm (fA (e s)))) = _
    rw [e.apply_symm_apply]
    rfl
  have he : ∀ a b, Bijective fun γ : Path.Homotopic.Quotient a b => γ.map ec :=
    bijective_quotient_map_of_isClopen_range (j := ec) e.isEmbedding
      (show IsClopen (range e) from e.surjective.range_eq ▸ isClopen_univ)
  obtain ⟨η, hη⟩ := exists_isNaturalFamily_of_inner hf
  obtain ⟨δ, hδ, hδη⟩ := hη.exists_lift (i := i) (g := fm) (fun a b γ γ' hγ =>
    (bijective_quotient_map_of_isClopen_range (j := esc) es.isEmbedding
      (show IsClopen (range es) from es.surjective.range_eq ▸ isClopen_univ) a b).1
        (hinj.quotient_map_injective _ _ (by
        induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
        induction γ' using Path.Homotopic.Quotient.ind with | mk q => ?_
        exact hγ))) hfm fun a b γ h₁ h₂ => by
    obtain ⟨d, hd⟩ := hmal (e a) (e b) γ (fun β => by
      obtain ⟨β, rfl⟩ := (he a a).2 β
      obtain ⟨α, hα⟩ := h₁ β
      exact ⟨α.map ec, by
        rwa [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]⟩) fun α => by
      obtain ⟨α, rfl⟩ := (he b b).2 α
      obtain ⟨β, hβ⟩ := h₂ α
      exact ⟨β.map ec, by
        rwa [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]⟩
    obtain ⟨d, rfl⟩ := (he a b).2 d
    exact ⟨d, Path.Homotopic.Quotient.map_comp.trans hd⟩
  have hsphere : ∀ s : m.surface.carrier, IsEmpty
      (connectedComponent s ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun s => ⟨fun φ => (hns _ (e s).2).false ((((e.image _).trans
      (Homeomorph.setCongr (show e '' connectedComponent s = connectedComponent (e s) by
        simpa [connectedComponentIn_univ, e.range_coe] using
          e.image_connectedComponentIn (mem_univ s)))).trans
        ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
          (connectedComponentIn_eq_image (F := {y | h y = 0}) (e s).2).symm))).symm.trans φ)⟩
  obtain ⟨K, hK, hKδ⟩ := hδ.exists_isotopy hsphere
  let KS : I → S → S := fun t x => es (K (t, es.symm x))
  have hKSb : ∀ t, Bijective (KS t) := fun t =>
    (es.bijective.comp (hK t)).comp es.symm.bijective
  obtain ⟨E, hlev, hES, hEid⟩ := exists_levelHomeomorph_collar
    (isClosed_eq (hh.contMDiff.continuous.comp continuous_subtype_val) continuous_const) hc hc0
    (fun t r => KS (t * σ r))
    (es.continuous.comp ((map_continuous K).comp (Continuous.prodMk (by fun_prop)
      (es.symm.continuous.comp (continuous_snd.comp continuous_snd)))))
    (fun t r => hKSb _) fun t x => by simp [KS]
  have hE0 : ∀ x, E (0, x) = (0, x) := hEid 0 fun r x => by simp [KS]
  have hsymm : ∀ p, (E.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← E.apply_symm_apply p, hlev]
  let G : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x} :=
    { toFun := fun x => (E (1, x)).2
      invFun := fun x => (E.symm (1, x)).2
      left_inv := fun x => by
        show (E.symm (1, (E (1, x)).2)).2 = x
        rw [show (1, (E (1, x)).2) = E (1, x) from Prod.ext (hlev (1, x)).symm rfl,
          E.symm_apply_apply]
      right_inv := fun x => by
        show (E (1, (E.symm (1, x)).2)).2 = x
        rw [show (1, (E.symm (1, x)).2) = E.symm (1, x) from Prod.ext (hsymm (1, x)).symm rfl,
          E.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨f.trans G.symm, ⟨((Homeomorph.refl I).prodCongr f).trans E.symm, fun p => hsymm _,
    fun x => E.symm_apply_eq.2 (hE0 _).symm, fun x => Prod.ext (hsymm _) rfl⟩, ?_⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id {x // 0 ≤ h x})
      (G : C({x // 0 ≤ h x}, {x // 0 ≤ h x})) :=
    ⟨⟨fun p => (E p).2, by fun_prop⟩, fun x => congrArg Prod.snd (hE0 x), fun x => rfl⟩
  have hend : ∀ s, f (i s) = G (i s) := fun s => by
    rw [← hfm]
    show _ = (E (1, (es s : {x // 0 ≤ h x}))).2
    rw [hES]
    show i (fm s) = (KS (1 * σ 0) (es s) : {x // 0 ≤ h x})
    simp [KS, i]
    rfl
  have htrack : ∀ s, η (i s) =
      (Path.Homotopic.Quotient.mk (H.evalAt (i s))).cast rfl (hend s) := fun s => by
    have hs := hδη s
    rw [← hKδ s] at hs
    have hpath : Path.Homotopic.Quotient.mk ((K.evalAt s).map i.continuous) =
        (Path.Homotopic.Quotient.mk (H.evalAt (i s))).cast rfl
          ((hfm s).trans (hend s)) := by
      rw [← Path.Homotopic.Quotient.mk_cast]
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
      show i (K (t, s)) = (E (t, (es s : {x // 0 ≤ h x}))).2
      rw [hES]
      show i (K (t, s)) = (KS (t * σ 0) (es s) : {x // 0 ≤ h x})
      simp [KS]
      rfl
    have h2 := congrArg (fun r => Path.Homotopic.Quotient.cast r rfl (hfm s).symm)
      (hpath.symm.trans hs)
    erw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_cast,
      Path.Homotopic.Quotient.cast_rfl_rfl] at h2
    exact h2.symm
  intro x hx y hy p
  obtain ⟨s, hs⟩ := es.surjective ⟨x, hx⟩
  obtain ⟨t, ht⟩ := es.surjective ⟨y, hy⟩
  obtain rfl : i s = x := congrArg Subtype.val hs
  obtain rfl : i t = y := congrArg Subtype.val ht
  have hfix : ∀ s, G.symm (f (i s)) = i s := fun s => by rw [hend, G.symm_apply_apply]
  refine ⟨hfix s, hfix t, ?_⟩
  have h₁ := hη (i s) (i t) (Path.Homotopic.Quotient.mk p)
  rw [htrack, htrack] at h₁
  have h₂ := eq_cast_of_trans_eq (hend s) (hend t) h₁
    (isNaturalFamily_evalAt H (i s) (i t) (Path.Homotopic.Quotient.mk p))
  have h₃ := congrArg (fun r => Path.Homotopic.Quotient.cast
    (Path.Homotopic.Quotient.map r (G.symm : C({x // 0 ≤ h x}, {x // 0 ≤ h x})))
      (hfix s).symm (hfix t).symm) h₂
  obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1
    (h₃ : Path.Homotopic.Quotient.mk (((p.map f.continuous).map G.symm.continuous).cast
      (hfix s).symm (hfix t).symm) = Path.Homotopic.Quotient.mk
        ((((p.map G.continuous).cast (hend s) (hend t)).map G.symm.continuous).cast
          (hfix s).symm (hfix t).symm))
  refine ⟨F.cast ?_ ?_⟩
  · ext u
    rfl
  · ext u
    exact congrArg Subtype.val (G.symm_apply_apply (p u))

end Chartwise

end Canon
