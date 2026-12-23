import Canon.Other.Proofs.Lemmas.FiniteGauge.Monodromy
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Bundles are determined by their monodromy

Over a path connected, locally path connected base, fibre points with the same monodromy
homomorphism are matched by exactly one isomorphism. In particular the gauge group of a bundle is
the centraliser of the image of its monodromy.
-/

universe u v

open MulOpposite Topology

namespace Canon.FiniteGauge.PrincipalBundle

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] {P Q : PrincipalBundle G X}
  {x : X}

theorem transport_eq_of_lift {y z : X} (δ : Path y z) (e : P.proj ⁻¹' {y})
    {Γ : unitInterval → P.TotalSpace} (hΓ : Continuous Γ) (hlift : P.proj ∘ Γ = δ)
    (h0 : Γ 0 = e.1) : (P.transport (.mk δ) e).1 = Γ 1 :=
  (congr_fun ((P.isCoveringMap.eq_liftPath_iff (γ := δ.toContinuousMap) (e := e.1)
    (γ_0 := δ.source.trans e.2.symm)).mpr ⟨hΓ, hlift, h0⟩) 1).symm

/-- The candidate image of `p`: write `p` as a translate of a transport of `e` and apply the same
translation and transport to `e'`. -/
def IsMatch (P Q : PrincipalBundle G X) (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) {y : X}
    (p : P.proj ⁻¹' {y}) (q : Q.proj ⁻¹' {y}) : Prop :=
  ∃ (γ : Path.Homotopic.Quotient x y) (g : Gᵐᵒᵖ),
    P.fiberSMul g (P.transport γ e) = p ∧ Q.fiberSMul g (Q.transport γ e') = q

section Match

variable {e : P.proj ⁻¹' {x}} {e' : Q.proj ⁻¹' {x}}

theorem IsMatch.symm {y : X} {p : P.proj ⁻¹' {y}} {q : Q.proj ⁻¹' {y}}
    (h : IsMatch P Q e e' p q) : IsMatch Q P e' e q p := by
  obtain ⟨γ, g, hp, hq⟩ := h
  exact ⟨γ, g, hq, hp⟩

theorem exists_isMatch [PathConnectedSpace X] {y : X} (p : P.proj ⁻¹' {y}) :
    ∃ q, IsMatch P Q e e' p q := by
  let γ : Path.Homotopic.Quotient x y := .mk (PathConnectedSpace.somePath x y)
  obtain ⟨g, hg⟩ := P.exists_fiberSMul_eq (P.transport γ e) p
  exact ⟨_, γ, g, hg, rfl⟩

theorem IsMatch.unique (hh : P.monodromyHom e = Q.monodromyHom e') {y : X} {p : P.proj ⁻¹' {y}}
    {q q' : Q.proj ⁻¹' {y}} (h : IsMatch P Q e e' p q) (h' : IsMatch P Q e e' p q') : q = q' := by
  obtain ⟨γ, g, hp, rfl⟩ := h
  obtain ⟨γ', g', hp', rfl⟩ := h'
  let l : FundamentalGroup X x := γ.trans γ'.symm
  have hPl : P.transport l e = P.transport γ'.symm (P.transport γ e) := P.transport_trans _ _ _
  have hg : g' = g * op (P.monodromyHom e l) := by
    refine P.fiberSMul_left_injective e ?_
    have := congrArg (P.transport γ'.symm) (hp'.trans hp.symm)
    rw [transport_fiberSMul, transport_fiberSMul, transport_symm, ← hPl,
      transport_eq_fiberSMul e l] at this
    simpa only [fiberSMul_mul] using this
  rw [hg, hh, fiberSMul_mul, ← transport_fiberSMul _ (op _), ← transport_eq_fiberSMul e' l,
    ← transport_trans]
  congr 1
  rw [show (l : Path.Homotopic.Quotient x x) = γ.trans γ'.symm from rfl,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

theorem IsMatch.fiberSMul {y : X} {p : P.proj ⁻¹' {y}} {q : Q.proj ⁻¹' {y}}
    (h : IsMatch P Q e e' p q) (g : Gᵐᵒᵖ) :
    IsMatch P Q e e' (P.fiberSMul g p) (Q.fiberSMul g q) := by
  obtain ⟨γ, k, rfl, rfl⟩ := h
  exact ⟨γ, g * k, P.fiberSMul_mul g k _, Q.fiberSMul_mul g k _⟩

theorem IsMatch.transport {y z : X} {p : P.proj ⁻¹' {y}} {q : Q.proj ⁻¹' {y}}
    (h : IsMatch P Q e e' p q) (δ : Path.Homotopic.Quotient y z) :
    IsMatch P Q e e' (P.transport δ p) (Q.transport δ q) := by
  obtain ⟨γ, g, rfl, rfl⟩ := h
  exact ⟨γ.trans δ, g, by rw [transport_trans, transport_fiberSMul],
    by rw [transport_trans, transport_fiberSMul]⟩

variable [PathConnectedSpace X]

/-- The map of total spaces sending each point to its match. -/
noncomputable def matchMap (P Q : PrincipalBundle G X) (e : P.proj ⁻¹' {x})
    (e' : Q.proj ⁻¹' {x}) (p : P.TotalSpace) : Q.TotalSpace :=
  (exists_isMatch (e := e) (e' := e') (⟨p, rfl⟩ : P.proj ⁻¹' {P.proj p})).choose.1

theorem proj_matchMap (p : P.TotalSpace) : Q.proj (matchMap P Q e e' p) = P.proj p :=
  (exists_isMatch (e := e) (e' := e') (⟨p, rfl⟩ : P.proj ⁻¹' {P.proj p})).choose.2

theorem matchMap_eq (hh : P.monodromyHom e = Q.monodromyHom e') {y : X} {p : P.proj ⁻¹' {y}}
    {q : Q.proj ⁻¹' {y}} (h : IsMatch P Q e e' p q) : matchMap P Q e e' p.1 = q.1 := by
  obtain ⟨p, rfl⟩ := p
  exact congrArg Subtype.val ((exists_isMatch (e := e) (e' := e') _).choose_spec.unique hh h)

theorem continuous_matchMap [LocallyPathConnectedSpace X]
    (hh : P.monodromyHom e = Q.monodromyHom e') : Continuous (matchMap P Q e e') := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨eP, hp, hPeq⟩ := P.isCoveringMap.isLocalHomeomorph p
  obtain ⟨eQ, hq, hQeq⟩ := Q.isCoveringMap.isLocalHomeomorph (matchMap P Q e e' p)
  have hyP : P.proj p ∈ eP.target := by rw [hPeq]; exact eP.map_source hp
  have hyQ : P.proj p ∈ eQ.target := by
    rw [← proj_matchMap (e := e) (e' := e') p, hQeq]
    exact eQ.map_source hq
  have hO : IsOpen (eP.target ∩ eQ.target) := eP.open_target.inter eQ.open_target
  let W := pathComponentIn (eP.target ∩ eQ.target) (P.proj p)
  have hWo : IsOpen W := hO.pathComponentIn _
  have hyW : P.proj p ∈ W := mem_pathComponentIn_self ⟨hyP, hyQ⟩
  have hev : matchMap P Q e e' =ᶠ[𝓝 p] fun p' ↦ eQ.symm (P.proj p') := by
    filter_upwards [eP.open_source.mem_nhds hp,
      (hWo.preimage P.isCoveringMap.continuous).mem_nhds hyW] with p' hp' hp'W
    obtain ⟨δ, hδ⟩ := (hp'W : JoinedIn (eP.target ∩ eQ.target) (P.proj p) (P.proj p'))
    have hPlift : (P.transport (.mk δ) ⟨p, rfl⟩).1 = p' := by
      rw [transport_eq_of_lift δ ⟨p, rfl⟩ (Γ := fun t ↦ eP.symm (δ t))
        (eP.continuousOn_symm.comp_continuous δ.continuous fun t ↦ (hδ t).1)
        (funext fun t ↦ by simp [hPeq, eP.right_inv (hδ t).1])
        (by simp [hPeq, eP.left_inv hp]), δ.target, hPeq, eP.left_inv hp']
    have hmatch := (exists_isMatch (e := e) (e' := e')
      (⟨p, rfl⟩ : P.proj ⁻¹' {P.proj p})).choose_spec.transport (.mk δ)
    have heq := matchMap_eq hh hmatch
    rw [hPlift] at heq
    rw [heq, transport_eq_of_lift δ _ (Γ := fun t ↦ eQ.symm (δ t))
      (eQ.continuousOn_symm.comp_continuous δ.continuous fun t ↦ (hδ t).2)
      (funext fun t ↦ by simp [hQeq, eQ.right_inv (hδ t).2]) ?_, δ.target]
    exact (congrArg eQ.symm (δ.source.trans ((proj_matchMap p).symm.trans
      (congr_fun hQeq _)))).trans (eQ.left_inv hq)
  exact ((eQ.continuousAt_symm hyQ).comp P.isCoveringMap.continuous.continuousAt).congr hev.symm

theorem matchMap_matchMap (hh : P.monodromyHom e = Q.monodromyHom e') (p : P.TotalSpace) :
    matchMap Q P e' e (matchMap P Q e e' p) = p :=
  matchMap_eq (p := ⟨_, proj_matchMap p⟩) (q := ⟨p, rfl⟩) hh.symm
    (exists_isMatch (e := e) (e' := e') _).choose_spec.symm

variable [LocallyPathConnectedSpace X]

/-- The isomorphism sending `e` to `e'` when both have the same monodromy homomorphism. -/
noncomputable def isoOfMonodromyEq (hh : P.monodromyHom e = Q.monodromyHom e') : P.Iso Q where
  toHomeomorph :=
    { toFun := matchMap P Q e e'
      invFun := matchMap Q P e' e
      left_inv := matchMap_matchMap hh
      right_inv := matchMap_matchMap hh.symm
      continuous_toFun := continuous_matchMap hh
      continuous_invFun := continuous_matchMap hh.symm }
  map_smul' g p := matchMap_eq (p := P.fiberSMul g ⟨p, rfl⟩) hh
    ((exists_isMatch (e := e) (e' := e') _).choose_spec.fiberSMul g)
  proj_apply' := proj_matchMap

theorem mapFiber_isoOfMonodromyEq (hh : P.monodromyHom e = Q.monodromyHom e') :
    (isoOfMonodromyEq hh).mapFiber e = e' :=
  Subtype.ext <| matchMap_eq hh ⟨Path.Homotopic.Quotient.refl x, 1,
    by rw [transport_refl, fiberSMul_one], by rw [transport_refl, fiberSMul_one]⟩

end Match

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Bundles are isomorphic exactly when their monodromies are conjugate. -/
theorem nonempty_iso_iff (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) :
    Nonempty (P.Iso Q) ↔ IsConjHom (P.monodromyHom e) (Q.monodromyHom e') := by
  constructor
  · rintro ⟨φ⟩
    rw [← φ.monodromyHom_mapFiber e]
    exact isConjHom_monodromyHom _ _
  · rintro ⟨g, hg⟩
    refine ⟨isoOfMonodromyEq (e := e) (e' := Q.fiberSMul (op g) e') (MonoidHom.ext fun γ ↦ ?_)⟩
    simp [monodromyHom_fiberSMul, hg, mul_assoc]

/-- The gauge group is in bijection with the centraliser of the image of the monodromy. -/
theorem card_aut (e : P.proj ⁻¹' {x}) :
    Nat.card P.Aut = Nat.card (imageCentralizer (P.monodromyHom e)) := by
  have key : ∀ g : G, g ∈ imageCentralizer (P.monodromyHom e) ↔
      P.monodromyHom e = P.monodromyHom (P.fiberSMul (op g) e) := fun g ↦ by
    rw [mem_imageCentralizer_iff, DFunLike.ext_iff]
    refine forall_congr' fun γ ↦ ?_
    rw [monodromyHom_fiberSMul]
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
  let f : imageCentralizer (P.monodromyHom e) → P.Aut := fun g ↦
    isoOfMonodromyEq ((key g.1).mp g.2)
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun g g' h ↦ ?_, fun a ↦ ?_⟩)).symm
  · have h' := congrArg (fun φ : P.Aut ↦ φ.mapFiber e) h
    simp only [f, mapFiber_isoOfMonodromyEq] at h'
    exact Subtype.ext (op_injective (P.fiberSMul_left_injective e h'))
  · obtain ⟨g, hg⟩ := P.exists_fiberSMul_eq e (a.mapFiber e)
    have hg' : g.unop ∈ imageCentralizer (P.monodromyHom e) := by
      rw [key, op_unop, hg, a.monodromyHom_mapFiber]
    exact ⟨⟨g.unop, hg'⟩, Iso.eq_of_mapFiber_eq e (by
      simp only [f, mapFiber_isoOfMonodromyEq, op_unop, hg])⟩

end Canon.FiniteGauge.PrincipalBundle
