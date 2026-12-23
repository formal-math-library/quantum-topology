/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FinitenessSupport
import Canon.Lemmas.OblomkovRozansky.FrameTowers

/-!
# From chain spaces to towers of frames

Where the moved matrices of all slots agree with `Y`, a chain is determined by its triple and its
frames.  So a finite module over a chain space killed by the gaps of the slots is one over the
tower of all frames, with the same forms, and the homology of its forms on a cover of the chains
pulled back from the triples is that on the tower.

## Main definitions

* `MatrixFactorization.RootModule.restrictAlong`: a module seen over the target of a map.

## Main results

* `OblomkovRozansky.finiteDimensional_homology_of_tower`: finiteness passes from the tower to a
  module killed by the gaps.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace LocalizedCech
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S T : BorelSpace G R₀ n ℓ}

namespace BorelSpace.CopyMap

/-- Regular functions carried along a map. -/
def comapRing (π : CopyMap S T) : T.ring →ₐ[ℂ] S.ring where
  toFun a := ⟨fun z => (a : T.Point → ℂ) (π.toFun z), π.regular a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable (π : CopyMap S T) (hπ : ∀ (h : EquivGroup G n ℓ) z, π.toFun (h • z) = h • π.toFun z)
include hπ

theorem comapRing_ringRep (h : EquivGroup G n ℓ) (a : T.ring) :
    π.comapRing (T.ringRep h a) = S.ringRep h (π.comapRing a) := by
  refine Subtype.ext (funext fun z => ?_)
  show (a : T.Point → ℂ) (h⁻¹ • π.toFun z) = (a : T.Point → ℂ) (π.toFun (h⁻¹ • z))
  rw [hπ]

theorem comapRing_rootDerivation (r : Root n ℓ) (a : T.ring) :
    π.comapRing (T.rootDerivation r a) = S.rootDerivation r (π.comapRing a) := by
  refine (curveDeriv_linearMap π.comapRing.toLinearMap
    (rootCurve_mem T.isRationalRep_ringRep r a)).symm.trans
      (congrArg curveDeriv (funext fun t => ?_))
  exact π.comapRing_ringRep hπ _ a

end BorelSpace.CopyMap

namespace RootModule

variable (M : RootModule S) (π : CopyMap S T)
  (hπ : ∀ (h : EquivGroup G n ℓ) z, π.toFun (h • z) = h • π.toFun z)
  (hsurj : ∀ f : S.ring, ∃ a : T.ring, ∀ m : M.carrier, f • m = π.comapRing a • m)

/-- A module on which every function acts as one carried along a map, over the target. -/
def restrictAlong : RootModule T where
  carrier := M.carrier
  module := Module.compHom M.carrier π.comapRing.toRingHom
  scalarTower := by
    let := Module.compHom M.carrier π.comapRing.toRingHom
    refine ⟨fun c f m => ?_⟩
    show π.comapRing (c • f) • m = c • π.comapRing f • m
    rw [map_smul, smul_assoc]
  action := M.action
  action_smul x f m := by
    show M.action x (π.comapRing f • m) = π.comapRing _ • M.action x m
    rw [M.action_smul, π.comapRing_ringRep hπ]
  iSup_weightVectors := M.iSup_weightVectors
  operator := M.operator
  operator_smul r f m := by
    show M.operator r (π.comapRing f • m) =
      π.comapRing (T.rootDerivation r f) • m + π.comapRing f • M.operator r m
    rw [M.operator_smul, π.comapRing_rootDerivation hπ]
  operator_action := M.operator_action
  relations := M.relations
  nilpotent := M.nilpotent
  finite := by
    let := Module.compHom M.carrier π.comapRing.toRingHom
    obtain ⟨s, hs⟩ := M.finite.fg_top
    refine ⟨⟨s, Submodule.eq_top_iff'.2 fun m => ?_⟩⟩
    have hm : m ∈ Submodule.span S.ring (s : Set M.carrier) := hs ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm => exact Submodule.subset_span hm
    | zero => exact zero_mem _
    | add m m' _ _ hm hm' => exact add_mem hm hm'
    | smul f m _ hm =>
      obtain ⟨a, ha⟩ := hsurj f
      exact (ha m).symm ▸ Submodule.smul_mem _ a hm

variable {ι : Type} [LinearOrder ι] (ψ : T.CoverFamily ι)
  (hweight : ∀ i, (CoverFamily.pull π ψ).weight i = ψ.weight i)

include hweight in
/-- The forms of the module on a carried cover have the homology of those over the target. -/
theorem finiteDimensional_homology_of_restrictAlong (I : Finset ι) (c : FormsTorus n ℓ →* ℂˣ)
    (h : FiniteDimensional ℂ (((M.restrictAlong π hπ hsurj).formsModule ψ).Homology I c)) :
    FiniteDimensional ℂ ((M.formsModule (CoverFamily.pull π ψ)).Homology I c) := by
  have heval : (CoverFamily.pull π ψ).evalRing = π.comapRing.comp ψ.evalRing :=
    MvPolynomial.algHom_ext fun i => Subtype.ext (funext fun z => by
      simp [CoverFamily.evalRing, CoverFamily.eval, CoverFamily.pull]; rfl)
  let f : ((M.restrictAlong π hπ hsurj).formsModule ψ).carrier →ₗ[MvPolynomial ι ℂ]
      (M.formsModule (CoverFamily.pull π ψ)).carrier :=
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun p m => funext fun U =>
        congrArg (fun g : S.ring => g • (show M.carrier from m U))
          (DFunLike.congr_fun heval p).symm }
  have hχ : (CoverFamily.pull π ψ).formsCharacter = ψ.formsCharacter := funext fun i => by
    rw [CoverFamily.formsCharacter, CoverFamily.formsCharacter, CoverFamily.signedWeight,
      CoverFamily.signedWeight, hweight]
  refine LinearEquiv.finiteDimensional (WeightedModule.homologyEquiv (f := f) (c := c) (c' := c)
    (fun _ => rfl) fun j J _ k => ?_)
  rw [show WeightedModule.weightProd (CoverFamily.pull π ψ).formsCharacter J =
    WeightedModule.weightProd ψ.formsCharacter J by rw [hχ]]
  exact Set.bijOn_id _

end RootModule

end MatrixFactorization

namespace OblomkovRozansky

variable {n l : ℕ}

/-- A regular function of the frame of a copy in a list is carried from the tower. -/
theorem exists_comapRing_frame (ks : List (Fin l)) {k : Fin l} (hk : k ∈ ks)
    {a : GL (Fin n) ℂ → ℂ} (ha : a ∈ regularFunctions (Fin n) ℂ) :
    ∃ b : (frameTower n l ks).ring,
      ∀ z, ((chainTower ks).comapRing b : ChainPoint n l → ℂ) z = a ((z.flag k).1.g 0) := by
  induction ks with
  | nil => exact absurd hk List.not_mem_nil
  | cons k' ks ih =>
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨⟨_, snd_mem_prodRing ha⟩, fun _ => rfl⟩
    · obtain ⟨b, hb⟩ := ih hk
      exact ⟨⟨_, fst_mem_prodRing b.2⟩, hb⟩

-- the ring of a chain space reduces before the general instance is looked up
local instance chainRootModule (M : RootModule (chainSpace n l)) :
    Module (chainSpace n l).ring M.carrier :=
  M.module

local instance chainRootScalarTower (M : RootModule (chainSpace n l)) :
    IsScalarTower ℂ (chainSpace n l).ring M.carrier :=
  M.scalarTower

variable (M : RootModule (chainSpace n l))
  (hJ : ∀ (s : Fin (l + 1)) (i j : Fin n) (m : M.carrier), slotGap s i j • m = 0)

include hJ in
/-- On a module killed by the gaps every function acts as one carried from the tower of all
frames. -/
theorem exists_comapRing_smul_eq (f : (chainSpace n l).ring) :
    ∃ a : (frameTower n l (List.finRange l)).ring,
      ∀ m : M.carrier, f • m = (chainTower (List.finRange l)).comapRing a • m := by
  let π := chainTower (n := n) (List.finRange l)
  let θ : (chainSpace n l).ring →ₐ[ℂ] Module.End ℂ M.carrier := Algebra.lsmul ℂ ℂ M.carrier
  suffices key : θ f ∈ (θ.comp π.comapRing).range by
    obtain ⟨a, ha⟩ := key
    exact ⟨a, fun m => (LinearMap.congr_fun ha m).symm⟩
  have hgap : ∀ s i j, θ (slotGap s i j) = 0 := fun s i j => LinearMap.ext (hJ s i j)
  have htriple : ∀ a : FreeTriple.functions n, ∀ e : (chainSpace n l).ring,
      (∀ z, (e : ChainPoint n l → ℂ) z = (a : FreeTriple n → ℂ) z.base.triple) →
        θ e ∈ (θ.comp π.comapRing).range := fun a e he =>
    ⟨⟨_, (towerTriple (List.finRange l)).regular a.1 a.2⟩,
      congrArg θ (Subtype.ext (funext fun z =>
        (congrArg (a : FreeTriple n → ℂ) (towerPoint_chainTowerPoint _ z)).trans (he z).symm))⟩
  have hflag : ∀ (k : Fin l) (u : GL (Fin n) ℂ → ℂ), u ∈ regularFunctions (Fin n) ℂ →
      ∀ e : (chainSpace n l).ring,
        (∀ z, (e : ChainPoint n l → ℂ) z = u ((z.flag k).1.g 0)) →
          θ e ∈ (θ.comp π.comapRing).range := fun k u hu e he => by
    obtain ⟨b, hb⟩ := exists_comapRing_frame _ (List.mem_finRange k) hu
    exact ⟨b, congrArg θ (Subtype.ext (funext fun z => (hb z).trans (he z).symm))⟩
  have hflagY : ∀ (k : Fin l) (i j : Fin n) (e : (chainSpace n l).ring),
      (∀ z, (e : ChainPoint n l → ℂ) z = (z.flag k).1.Y 0 i j) →
        θ e ∈ (θ.comp π.comapRing).range := fun k i j e he => by
    choose b hb using fun p q => exists_comapRing_frame (n := n) _ (List.mem_finRange k)
      (LinearAlgebraicGroup.entry_mem_regularFunctions ℂ p q)
    choose c hc using fun p q => exists_comapRing_frame (n := n) _ (List.mem_finRange k)
      (LinearAlgebraicGroup.inverse_mem_regularFunctions
        (LinearAlgebraicGroup.entry_mem_regularFunctions (n := Fin n) ℂ p q))
    let BY : Matrix (Fin n) (Fin n) (frameTower n l (List.finRange l)).ring :=
      Matrix.of fun p q => ⟨_, (towerTriple (List.finRange l)).regular _ (FreeTriple.entry 1 p q).2⟩
    let P := π.comapRing.mapMatrix (m := Fin n)
    let Q := θ.mapMatrix (m := Fin n)
    let Yk : Matrix (Fin n) (Fin n) (chainSpace n l).ring := Matrix.of fun p q =>
      ⟨fun z => (z.flag k).1.Y 0 p q, flag_mem_chainRing k ⟨_, Y_mem_configRing 0 p q, rfl⟩⟩
    let B := P (Matrix.of b)
    let C := P (Matrix.of c)
    let ev (z : ChainPoint n l) : (chainSpace n l).ring →ₐ[ℂ] ℂ :=
      (Pi.evalAlgHom ℂ _ z).comp (chainRing n l).val
    have hB : ∀ z, (ev z).mapMatrix B = ((z.flag k).1.g 0).val := fun z =>
      Matrix.ext fun p q => hb p q z
    have hC : ∀ z, (ev z).mapMatrix C = (((z.flag k).1.g 0)⁻¹).val := fun z =>
      Matrix.ext fun p q => hc p q z
    have hBY : ∀ z, (ev z).mapMatrix (P BY) = z.base.triple.Y := fun z => Matrix.ext fun p q =>
      congrArg (fun t : FreeTriple n => t.pair 1 p q) (towerPoint_chainTowerPoint _ z)
    have hYk : ∀ z, (ev z).mapMatrix Yk = (z.flag k).1.Y 0 := fun _ => rfl
    have hCB : C * B = 1 := Matrix.ext fun p q => Subtype.ext (funext fun z =>
      congrFun (congrFun (show (ev z).mapMatrix (C * B) = (ev z).mapMatrix 1 by
        rw [map_mul, map_one, hB, hC, Units.inv_mul]) p) q)
    have hmid : Q (B * Yk * C) = Q (P BY) := Matrix.ext fun p q => by
      have h : (B * Yk * C) p q - P BY p q = slotGap k.succ p q := Subtype.ext (funext fun z => by
        have e₁ := congrFun (congrFun (show (ev z).mapMatrix (B * Yk * C) =
          slotMatrix k.succ.castSucc z by
            rw [map_mul, map_mul, hB, hC, hYk, slotMatrix_succ]) p) q
        exact congrArg₂ (· - ·) e₁ (congrFun (congrFun (hBY z) p) q))
      exact sub_eq_zero.1 ((map_sub θ _ _).symm.trans ((congrArg θ h).trans (hgap _ p q)))
    have hQ : Q Yk = Q (P (Matrix.of c * BY * Matrix.of b)) := calc
      Q Yk = Q (C * (B * Yk * C) * B) := by
        rw [← mul_assoc, ← mul_assoc, hCB, one_mul, mul_assoc, hCB, mul_one]
      _ = Q C * Q (P BY) * Q B := by rw [map_mul, map_mul, hmid]
      _ = Q (P (Matrix.of c * BY * Matrix.of b)) := by simp only [map_mul, B, C]
    exact ⟨(Matrix.of c * BY * Matrix.of b) i j, (congrFun (congrFun hQ.symm i) j).trans
      (congrArg θ (Subtype.ext (funext fun z => (he z).symm)))⟩
  -- the functions that act as carried ones
  let A := ((θ.comp π.comapRing).range.comap θ).map (chainRing n l).val
  suffices hA : chainRing n l ≤ A by
    obtain ⟨f', hf', e⟩ := hA f.2
    exact Subtype.ext e ▸ hf'
  have mk : ∀ e : (chainSpace n l).ring, θ e ∈ (θ.comp π.comapRing).range →
      (e : ChainPoint n l → ℂ) ∈ A := fun e he => ⟨e, he, rfl⟩
  refine Algebra.adjoin_le ?_
  rintro _ (⟨a, ha, rfl⟩ | ⟨⟨k, _, u, hu, rfl⟩, rfl⟩)
  · simp only [SetLike.mem_coe] at ha ⊢
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨t, ht, rfl⟩ | ⟨⟨p, q⟩, rfl⟩
      · exact mk ⟨_, base_mem_chainRing (triple_mem_restrictedRing ht)⟩
          (htriple ⟨t, ht⟩ _ fun _ => rfl)
      · let eY : (chainSpace n l).ring := ⟨fun z => z.base.triple.Y p q,
          base_mem_chainRing (triple_mem_restrictedRing (FreeTriple.entry 1 p q).2)⟩
        let eY' : (chainSpace n l).ring :=
          ⟨fun z => z.base.Y' p q, base_mem_chainRing (Y'_mem_restrictedRing p q)⟩
        have h : θ eY' = θ eY := by
          refine sub_eq_zero.1 ((map_sub θ _ _).symm.trans (Eq.trans ?_ (hgap 0 p q)))
          refine congrArg θ (Subtype.ext (funext fun z => ?_))
          show z.base.Y' p q - z.base.triple.Y p q =
            (slotMatrix (0 : Fin (l + 1)).castSucc z - z.base.triple.Y) p q
          rw [slotMatrix_zero, Matrix.sub_apply]
        exact mk eY' (h ▸ htriple (FreeTriple.entry 1 p q) eY fun _ => rfl)
    | algebraMap c => exact A.algebraMap_mem c
    | add a b _ _ iha ihb => exact add_mem iha ihb
    | mul a b _ _ iha ihb => exact mul_mem iha ihb
  · simp only [SetLike.mem_coe] at hu ⊢
    induction hu using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨p, rfl⟩ | ⟨⟨a, p, q⟩, rfl⟩) | ⟨a, rfl⟩) | ⟨⟨a, p, q⟩, rfl⟩
      · convert A.zero_mem using 1
        funext z
        exact congrFun (congrFun (z.flag k).2 p.1) p.2
      · obtain rfl := Subsingleton.elim a 0
        exact mk ⟨_, flag_mem_chainRing k ⟨_, g_mem_configRing 0 p q, rfl⟩⟩
          (hflag k _ (LinearAlgebraicGroup.entry_mem_regularFunctions ℂ p q) _ fun _ => rfl)
      · obtain rfl := Subsingleton.elim a 0
        exact mk ⟨_, flag_mem_chainRing k ⟨_, detInv_mem_configRing 0, rfl⟩⟩
          (hflag k _ (LinearAlgebraicGroup.det_inv_mem_regularFunctions ℂ) _ fun _ => rfl)
      · obtain rfl := Subsingleton.elim a 0
        exact mk ⟨_, flag_mem_chainRing k ⟨_, Y_mem_configRing 0 p q, rfl⟩⟩
          (hflagY k p q _ fun _ => rfl)
    | algebraMap c => exact A.algebraMap_mem c
    | add a b _ _ iha ihb => exact add_mem iha ihb
    | mul a b _ _ iha ihb => exact mul_mem iha ihb

variable {ι : Type} [LinearOrder ι]

include hJ in
/-- **Transfer.** A module over a chain space killed by the gaps has finite-dimensional homology
of forms as soon as every module over the tower of all frames has. -/
theorem finiteDimensional_homology_of_tower (φ : (freeTripleSpace n).CoverFamily ι) (I : Finset ι)
    (c : FormsTorus n (l + 1) →* ℂˣ)
    (h : ∀ M' : RootModule (frameTower n l (List.finRange l)), FiniteDimensional ℂ
      ((M'.formsModule (CoverFamily.pull (towerTriple (List.finRange l)) φ)).Homology I c)) :
    FiniteDimensional ℂ ((M.formsModule (CoverFamily.pull (chainTower (List.finRange l))
      (CoverFamily.pull (towerTriple (List.finRange l)) φ))).Homology I c) :=
  M.finiteDimensional_homology_of_restrictAlong (chainTower _)
    (fun g z => (chainTower _).map_smul g z) (exists_comapRing_smul_eq M hJ) _
    (fun _ => MonoidHom.ext fun _ => rfl) I c (h _)

end OblomkovRozansky
