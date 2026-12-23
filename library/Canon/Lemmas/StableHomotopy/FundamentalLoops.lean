import Canon.Lemmas.StableHomotopy.Truncation
import Canon.Lemmas.StableHomotopy.PathSpectrum
import Canon.Lemmas.StableHomotopy.HomotopyGroupFunctor
import Canon.Lemmas.StableHomotopy.CollapseLoop
import Canon.Lemmas.StableHomotopy.LocalizationTools

/-!
# Spectra with fundamental loops corepresent `π_0`

A family of fundamental loops on a spectrum `A` consists of loops `ℓ_n : I^n → A_n` that collapse
exactly the boundary of the cube onto the Hausdorff space `A_n`, for `n ≥ 1`, and that are
compatible with suspension.  Such a family presents `A` as a sphere spectrum, and this file proves
the two basic facts about the sphere spectrum from this presentation alone:

* the class of `ℓ_2` in `π_0 A` is not trivial;
* for every spectrum `X`, evaluation at this class is a bijection from the set `[A, X]` of
  morphisms in the homotopy category onto `π_0 X`, natural in `X`.

The inverse bijection sends the class of a loop `γ : I^m → X_m` to the composite of the inverse of
the inclusion `τ_m A → A` of the truncation, a weak equivalence, with the map `τ_m A → X` that is
given on `A_n = I^n / ∂I^n`, `n ≥ m`, by the iterated suspension of `γ`.

## Main results

* `SequentialSpectrum.FundamentalLoops`: a family of fundamental loops on a spectrum.
* `SequentialSpectrum.FundamentalLoops.unit_ne_one`: the fundamental class in `π_0 A` is not
  trivial.
* `SequentialSpectrum.FundamentalLoops.homotopyClassesEquiv`: the bijection `[A, X] ≃ π_0 X`.
* `SequentialSpectrum.FundamentalLoops.homotopyClassesEquiv_comp`: its naturality in `X`.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

namespace SequentialSpectrum

/-- A family of fundamental loops on a spectrum `A`: loops `ℓ_n : I^n → A_n` such that the
suspension of `ℓ_n` is `ℓ_{n+1}` and such that, for `n ≥ 1`, the space `A_n` is Hausdorff and
`ℓ_n` is onto and identifies two points only when both lie on the boundary of the cube. -/
structure FundamentalLoops (A : SequentialSpectrum.{u}) where
  /-- The fundamental loop of the `n`-th space. -/
  loop : ∀ n, GenLoop (Fin n) (A.space n) (A.base n)
  /-- The fundamental loops are compatible with suspension. -/
  suspendLoop_loop : ∀ n, A.suspendLoop n n (loop n) = loop (n + 1)
  /-- The spaces are Hausdorff from the first one on. -/
  t2Space : ∀ n, 0 < n → T2Space (A.space n)
  /-- The fundamental loops are onto from the first one on. -/
  surjective : ∀ n, 0 < n → Function.Surjective (loop n)
  /-- The fundamental loops identify only points of the boundary of the cube. -/
  eq_of_loop_eq : ∀ n (v v' : Fin n → I), loop n v = loop n v' →
    (v ∈ Cube.boundary (Fin n) ∧ v' ∈ Cube.boundary (Fin n)) ∨ v = v'

namespace FundamentalLoops

variable {A X Y : SequentialSpectrum.{u}} (F : FundamentalLoops A)

/-! ### The fundamental class is not trivial -/

/-- The fundamental loop of the `n`-th space, `n ≥ 1`, is not homotopic to the constant loop. -/
theorem loop_not_homotopic_const {n : ℕ} (hn : 0 < n) :
    ¬ GenLoop.Homotopic (F.loop n) GenLoop.const := by
  have : T2Space (A.space n) := F.t2Space n hn
  exact GenLoop.not_homotopic_const_of_collapse hn (F.loop n) (F.surjective n hn)
    (F.eq_of_loop_eq n)

/-- The class in `π_n (A_n)` of the fundamental loop of the `n`-th space. -/
def loopClass (n : ℕ) : HomotopyGroup (Fin n) (A.space n) (A.base n) :=
  Quotient.mk _ (F.loop n)

/-- The class of the fundamental loop in `π_n (A_n)`, `n ≥ 1`, is not trivial. -/
theorem loopClass_ne_one {n : ℕ} [Nonempty (Fin n)] : F.loopClass n ≠ 1 := by
  intro h
  rw [HomotopyGroup.one_def] at h
  exact F.loop_not_homotopic_const (Fin.pos_iff_nonempty.2 inferInstance) (Quotient.exact h)

/-- The suspension homomorphism takes the class of the fundamental loop of the `n`-th space to
the class of the fundamental loop of the next one. -/
theorem suspensionHom_loopClass (n : ℕ) [Nonempty (Fin n)] :
    A.suspensionHom n n (F.loopClass n) = F.loopClass (n + 1) :=
  congrArg (Quotient.mk _) (F.suspendLoop_loop n)

/-- The bonding maps of the colimit defining `π_0 A` take the class of the fundamental loop of the
second space to the classes of the fundamental loops of the later ones. -/
theorem bonding_loopClass (k : ℕ) :
    A.bonding 0 2 0 k (Nat.zero_le k) (F.loopClass 2) = F.loopClass (2 + k) := by
  induction k with
  | zero => exact A.bonding_self 0 2 0 _
  | succ k ih =>
    rw [A.bonding_succ 0 2 (Nat.zero_le k), ih]
    exact F.suspensionHom_loopClass (2 + k)

/-- The fundamental class of a spectrum with fundamental loops: the class in `π_0 A` of the
fundamental loop of the second space. -/
noncomputable def unit : A.homotopyGroup 0 :=
  A.homotopyGroupOf 0 0 (F.loopClass 2)

/-- The fundamental class is the class of the fundamental loop of each space from the second
one on. -/
theorem homotopyGroupOf_loopClass (j : ℕ) :
    A.homotopyGroupOf 0 j (F.loopClass (2 + j)) = F.unit := by
  rw [← F.bonding_loopClass j]
  exact A.homotopyGroupOf_bonding 0 (Nat.zero_le j) (F.loopClass 2)

/-- The fundamental class in `π_0` of a spectrum with fundamental loops is not trivial. -/
theorem unit_ne_one : F.unit ≠ 1 := by
  intro h
  rw [unit, ← map_one (A.homotopyGroupOf 0 0), homotopyGroupOf_eq_iff] at h
  obtain ⟨l, hi, hj, e⟩ := h
  rw [map_one] at e
  exact F.loopClass_ne_one ((F.bonding_loopClass l).symm.trans e)

include F in
/-- The group `π_0` of a spectrum with fundamental loops is not trivial. -/
theorem nontrivial_homotopyGroup : Nontrivial (A.homotopyGroup 0) :=
  ⟨⟨_, 1, F.unit_ne_one⟩⟩

/-! ### Maps out of the spaces of the spectrum -/

/-- The fundamental loop of the `n`-th space, `n ≥ 1`, is a quotient map. -/
theorem isQuotientMap_loop {n : ℕ} (hn : 0 < n) : Topology.IsQuotientMap (F.loop n).1 := by
  have : T2Space (A.space n) := F.t2Space n hn
  exact (F.loop n).1.continuous.isClosedMap.isQuotientMap (F.loop n).1.continuous
    (F.surjective n hn)

/-- A loop `L : I^n → T` factors through the fundamental loop of the `n`-th space. -/
theorem factorsThrough_loop {T : Type*} [TopologicalSpace T] {y : T} {n : ℕ}
    (L : GenLoop (Fin n) T y) : Function.FactorsThrough L.1 (F.loop n).1 := by
  intro v v' h
  rcases F.eq_of_loop_eq n v v' h with ⟨hv, hv'⟩ | rfl
  · exact (L.2 v hv).trans (L.2 v' hv').symm
  · rfl

/-- The map `A_n → T` that a loop `L : I^n → T` induces on the `n`-th space `A_n = I^n / ∂I^n`
of a spectrum with fundamental loops, `n ≥ 1`; for `n = 0` the constant map. -/
noncomputable def desc {T : Type*} [TopologicalSpace T] {y : T} {n : ℕ}
    (L : GenLoop (Fin n) T y) : C(A.space n, T) :=
  if hn : 0 < n then (F.isQuotientMap_loop hn).lift L.1 (F.factorsThrough_loop L)
  else ContinuousMap.const _ y

theorem desc_loop {T : Type*} [TopologicalSpace T] {y : T} {n : ℕ} (hn : 0 < n)
    (L : GenLoop (Fin n) T y) (v : Fin n → I) : F.desc L (F.loop n v) = L v := by
  rw [desc, dif_pos hn]
  exact congrArg (fun f : C(Fin n → I, T) => f v)
    ((F.isQuotientMap_loop hn).lift_comp L.1 (F.factorsThrough_loop L))

theorem desc_base {T : Type*} [TopologicalSpace T] {y : T} {n : ℕ}
    (L : GenLoop (Fin n) T y) : F.desc L (A.base n) = y := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hb : F.loop n (fun _ => 0) = A.base n := (F.loop n).2 _ Cube.zero_mem_boundary
    rw [← hb, F.desc_loop hn]
    exact L.2 _ Cube.zero_mem_boundary
  · rw [desc, dif_neg hn]
    rfl

/-- The map induced by the fundamental loop itself is the identity. -/
theorem desc_loop_self {n : ℕ} (hn : 0 < n) (x : A.space n) : F.desc (F.loop n) x = x := by
  obtain ⟨v, rfl⟩ := F.surjective n hn x
  exact F.desc_loop hn _ v

/-- The map induced by a loop is natural with respect to maps of spectra. -/
theorem app_desc (f : X ⟶ Y) {n : ℕ} (L : GenLoop (Fin n) (X.space n) (X.base n))
    (x : A.space n) : Hom.app f n (F.desc L x) = F.desc (f.mapLoop n L) x := by
  by_cases hn : 0 < n
  · obtain ⟨v, rfl⟩ := F.surjective n hn x
    rw [F.desc_loop hn, F.desc_loop hn]
    rfl
  · rw [desc, desc, dif_neg hn, dif_neg hn]
    exact f.app_base n

/-- The structure maps of the spectrum on the fundamental loops. -/
theorem structMap_loop (n : ℕ) (t : I) (v : Fin n → I) :
    A.structMap n (t, F.loop n v) = F.loop (n + 1) (Fin.cons t v) := by
  rw [← F.suspendLoop_loop n]
  rfl

/-- The iterated suspensions of a fundamental loop are the fundamental loops. -/
theorem iterSuspendLoop_loop {m n : ℕ} (h : m ≤ n) :
    A.iterSuspendLoop m (F.loop m) n = F.loop n := by
  induction n, h using Nat.le_induction with
  | base => exact A.iterSuspendLoop_self _
  | succ n h ih => rw [A.iterSuspendLoop_succ _ h, ih, F.suspendLoop_loop]

/-! ### The map of spectra classified by a loop -/

/-- The map of spectra `τ_m A → X` classified by a loop `γ : I^m → X_m`, `m ≥ 1`: on the space
`A_n = I^n / ∂I^n`, `n ≥ m`, it is induced by the iterated suspension of `γ`. -/
noncomputable def loopHom (m : ℕ) (hm : 0 < m) (γ : GenLoop (Fin m) (X.space m) (X.base m)) :
    A.truncation m ⟶ X where
  app n := (F.desc (X.iterSuspendLoop m γ n)).comp ⟨Subtype.val, continuous_subtype_val⟩
  app_base n := F.desc_base _
  app_structMap n t x := by
    obtain ⟨x, hx | rfl⟩ := x
    · have hn : 0 < n := lt_of_lt_of_le hm hx
      obtain ⟨v, rfl⟩ := F.surjective n hn x
      show F.desc (X.iterSuspendLoop m γ (n + 1)) (A.structMap n (t, F.loop n v)) =
        X.structMap n (t, F.desc (X.iterSuspendLoop m γ n) (F.loop n v))
      rw [F.structMap_loop, F.desc_loop (Nat.succ_pos n), F.desc_loop hn,
        X.iterSuspendLoop_succ γ hx]
      rfl
    · show F.desc (X.iterSuspendLoop m γ (n + 1)) (A.structMap n (t, A.base n)) =
        X.structMap n (t, F.desc (X.iterSuspendLoop m γ n) (A.base n))
      rw [A.structMap_base, F.desc_base, F.desc_base, X.structMap_base]

theorem loopHom_app_apply (m : ℕ) (hm : 0 < m) (γ : GenLoop (Fin m) (X.space m) (X.base m))
    (n : ℕ) (x : (A.truncation m).space n) :
    Hom.app (F.loopHom m hm γ) n x = F.desc (X.iterSuspendLoop m γ n) x.1 := rfl

/-- The map classified by the suspension of a loop is the restriction of the map classified by
the loop. -/
theorem truncationMap_loopHom (m : ℕ) (hm : 0 < m)
    (γ : GenLoop (Fin m) (X.space m) (X.base m)) :
    A.truncationMap m ≫ F.loopHom m hm γ =
      F.loopHom (m + 1) (Nat.succ_pos m) (X.suspendLoop m m γ) := by
  refine hom_ext fun n x => ?_
  obtain ⟨x, hx | rfl⟩ := x
  · show F.desc (X.iterSuspendLoop m γ n) x =
      F.desc (X.iterSuspendLoop (m + 1) (X.suspendLoop m m γ) n) x
    rw [X.iterSuspendLoop_suspendLoop γ hx]
  · show F.desc (X.iterSuspendLoop m γ n) (A.base n) =
      F.desc (X.iterSuspendLoop (m + 1) (X.suspendLoop m m γ) n) (A.base n)
    rw [F.desc_base, F.desc_base]

/-- The map classified by a loop is natural with respect to maps of spectra. -/
theorem loopHom_comp (m : ℕ) (hm : 0 < m) (γ : GenLoop (Fin m) (X.space m) (X.base m))
    (f : X ⟶ Y) : F.loopHom m hm γ ≫ f = F.loopHom m hm (f.mapLoop m γ) := by
  refine hom_ext fun n x => ?_
  show Hom.app f n (F.desc (X.iterSuspendLoop m γ n) x.1) =
    F.desc (Y.iterSuspendLoop m (f.mapLoop m γ) n) x.1
  rw [F.app_desc f, f.mapLoop_iterSuspendLoop]

/-- The map classified by the fundamental loop is the inclusion of the truncation. -/
theorem loopHom_loop (m : ℕ) (hm : 0 < m) : F.loopHom m hm (F.loop m) = A.truncationι m := by
  refine hom_ext fun n x => ?_
  obtain ⟨x, hx | rfl⟩ := x
  · show F.desc (A.iterSuspendLoop m (F.loop m) n) x = x
    rw [F.iterSuspendLoop_loop hx, F.desc_loop_self (lt_of_lt_of_le hm hx)]
  · exact F.desc_base _

/-- The fundamental loop of the `m`-th space as a loop in the truncation `τ_m A`. -/
def truncationLoop (m : ℕ) :
    GenLoop (Fin m) ((A.truncation m).space m) ((A.truncation m).base m) :=
  ⟨⟨fun v => ⟨F.loop m v, Or.inl le_rfl⟩, Continuous.subtype_mk (F.loop m).1.continuous _⟩,
    fun v hv => Subtype.ext ((F.loop m).2 v hv)⟩

theorem truncationι_mapLoop_truncationLoop (m : ℕ) :
    (A.truncationι m).mapLoop m (F.truncationLoop m) = F.loop m :=
  GenLoop.ext _ _ fun _ => rfl

/-- The map classified by a loop takes the fundamental loop to the loop. -/
theorem loopHom_mapLoop_truncationLoop (m : ℕ) (hm : 0 < m)
    (γ : GenLoop (Fin m) (X.space m) (X.base m)) :
    (F.loopHom m hm γ).mapLoop m (F.truncationLoop m) = γ := by
  refine GenLoop.ext _ _ fun v => ?_
  show F.desc (X.iterSuspendLoop m γ m) (F.loop m v) = γ v
  rw [X.iterSuspendLoop_self, F.desc_loop hm]

/-! ### The morphism of the homotopy category classified by a loop -/

/-- The morphism `A ⟶ X` of the homotopy category of spectra classified by a loop
`γ : I^m → X_m`, `m ≥ 1`: the inverse of the inclusion `τ_m A → A` followed by the map
`τ_m A → X` classified by `γ`. -/
noncomputable def classify (m : ℕ) (hm : 0 < m) (γ : GenLoop (Fin m) (X.space m) (X.base m)) :
    toHomotopyCategory.obj A ⟶ toHomotopyCategory.obj X :=
  (A.truncationIso m).inv ≫ toHomotopyCategory.map (F.loopHom m hm γ)

/-- A loop and its suspension classify the same morphism of the homotopy category. -/
theorem classify_suspendLoop (m : ℕ) (hm : 0 < m)
    (γ : GenLoop (Fin m) (X.space m) (X.base m)) :
    F.classify (m + 1) (Nat.succ_pos m) (X.suspendLoop m m γ) = F.classify m hm γ := by
  rw [classify, classify, ← F.truncationMap_loopHom m hm γ, Functor.map_comp, ← Category.assoc,
    A.truncationIso_inv_map_truncationMap]

/-- The morphism classified by a loop is natural with respect to maps of spectra. -/
theorem classify_comp (m : ℕ) (hm : 0 < m) (γ : GenLoop (Fin m) (X.space m) (X.base m))
    (f : X ⟶ Y) :
    F.classify m hm γ ≫ toHomotopyCategory.map f = F.classify m hm (f.mapLoop m γ) := by
  rw [classify, classify, Category.assoc, ← Functor.map_comp, F.loopHom_comp]

/-- The fundamental loops classify the identity. -/
theorem classify_loop (m : ℕ) (hm : 0 < m) : F.classify m hm (F.loop m) = 𝟙 _ := by
  rw [classify, F.loopHom_loop, ← truncationIso_hom, Iso.inv_hom_id]

/-- Homotopic loops classify the same morphism of the homotopy category: a homotopy of loops is
a loop in the path spectrum, whose evaluations at the times `0` and `1` agree in the homotopy
category. -/
theorem classify_eq_of_homotopic (m : ℕ) (hm : 0 < m)
    {γ γ' : GenLoop (Fin m) (X.space m) (X.base m)} (h : GenLoop.Homotopic γ γ') :
    F.classify m hm γ = F.classify m hm γ' := by
  obtain ⟨H⟩ := h
  let Γ : GenLoop (Fin m) (X.pathSpectrum.space m) (X.pathSpectrum.base m) :=
    ⟨(H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry, fun v hv =>
      ContinuousMap.ext fun t => (H.eq_fst t hv).trans (γ.2 v hv)⟩
  have h0 : (X.pathEval 0).mapLoop m Γ = γ := GenLoop.ext _ _ fun v => H.apply_zero v
  have h1 : (X.pathEval 1).mapLoop m Γ = γ' := GenLoop.ext _ _ fun v => H.apply_one v
  rw [← h0, ← h1, ← F.classify_comp m hm Γ, ← F.classify_comp m hm Γ,
    X.map_pathEval_eq toHomotopyCategory weakEquivalences.Q_inverts 0 1]

/-- The morphism classified by a loop in the space `X_{2+j}` takes the fundamental class to the
class of the loop in `π_0 X`. -/
theorem hoHomotopyGroup_map_classify (j : ℕ) (hm : 0 < 2 + j)
    (γ : GenLoop (Fin (2 + j)) (X.space (2 + j)) (X.base (2 + j))) :
    (hoHomotopyGroup 0).map (F.classify (2 + j) hm γ) F.unit =
      X.homotopyGroupOf 0 j (Quotient.mk _ γ) := by
  let ιT : (A.truncation (2 + j)).homotopyGroup 0 :=
    (A.truncation (2 + j)).homotopyGroupOf 0 j (Quotient.mk _ (F.truncationLoop (2 + j)))
  have h1 : (hoHomotopyGroup 0).map (A.truncationIso (2 + j)).hom ιT = F.unit := by
    rw [← F.homotopyGroupOf_loopClass j]
    exact congrArg (fun p => A.homotopyGroupOf 0 j (Quotient.mk _ p))
      (F.truncationι_mapLoop_truncationLoop (2 + j))
  have h2 : (hoHomotopyGroup 0).map (toHomotopyCategory.map (F.loopHom (2 + j) hm γ)) ιT =
      X.homotopyGroupOf 0 j (Quotient.mk _ γ) :=
    congrArg (fun p => X.homotopyGroupOf 0 j (Quotient.mk _ p))
      (F.loopHom_mapLoop_truncationLoop (2 + j) hm γ)
  have key := Functor.map_inv_comp_apply_map_hom (hoHomotopyGroup 0) (A.truncationIso (2 + j))
    (toHomotopyCategory.map (F.loopHom (2 + j) hm γ)) ιT
  exact (congrArg (fun a => (hoHomotopyGroup 0).map (F.classify (2 + j) hm γ) a) h1.symm).trans
    (key.trans h2)

/-! ### The bijection `[A, X] ≃ π_0 X` -/

/-- The morphism of the homotopy category classified by an element of a stage of the colimit
defining `π_0 X`. -/
noncomputable def classifyStage (X : SequentialSpectrum.{u}) (j : ℕ) (x : X.Stage 0 2 j) :
    toHomotopyCategory.obj A ⟶ toHomotopyCategory.obj X :=
  Quotient.lift (fun γ : GenLoop (Fin (2 + j)) (X.space (2 + j)) (X.base (2 + j)) =>
    F.classify (2 + j) (Nat.add_pos_left Nat.two_pos j) γ)
    (fun _ _ h => F.classify_eq_of_homotopic _ _ h) x

theorem classifyStage_bonding (X : SequentialSpectrum.{u}) (i j : ℕ) (h : i ≤ j)
    (x : X.Stage 0 2 i) :
    F.classifyStage X i x = F.classifyStage X j (X.bonding 0 2 i j h x) := by
  induction j, h using Nat.le_induction with
  | base => rw [X.bonding_self]
  | succ j h ih =>
    rw [X.bonding_succ 0 2 h, ih]
    generalize X.bonding 0 2 i j h x = y
    induction y using Quotient.inductionOn with
    | _ γ => exact (F.classify_suspendLoop (2 + j) (Nat.add_pos_left Nat.two_pos j) γ).symm

/-- The morphism `A ⟶ X` of the homotopy category of spectra classified by an element of
`π_0 X`. -/
noncomputable def classifyMap (X : SequentialSpectrum.{u}) (x : X.homotopyGroup 0) :
    toHomotopyCategory.obj A ⟶ toHomotopyCategory.obj X :=
  DirectLimit.lift (X.bonding 0 2) (fun j => F.classifyStage X j)
    (fun i j h x => F.classifyStage_bonding X i j h x) x

theorem classifyMap_comp (f : X ⟶ Y) (x : X.homotopyGroup 0) :
    F.classifyMap X x ≫ toHomotopyCategory.map f = F.classifyMap Y (f.homotopyGroupMap 0 x) := by
  induction x using DirectLimit.induction with
  | _ j x =>
    induction x using Quotient.inductionOn with
    | _ γ => exact F.classify_comp (2 + j) _ γ f

theorem classifyMap_unit : F.classifyMap A F.unit = 𝟙 _ :=
  F.classify_loop 2 _

theorem hoHomotopyGroup_map_classifyMap (X : SequentialSpectrum.{u}) (x : X.homotopyGroup 0) :
    (hoHomotopyGroup 0).map (F.classifyMap X x) F.unit = x := by
  induction x using DirectLimit.induction with
  | _ j x =>
    induction x using Quotient.inductionOn with
    | _ γ => exact F.hoHomotopyGroup_map_classify j _ γ

/-- Every element of `π_0 X` classifies exactly one morphism `A ⟶ X` of the homotopy category of
spectra, for a spectrum `A` with fundamental loops. -/
theorem classifyMap_bijective (X : SequentialSpectrum.{u}) :
    Function.Bijective (F.classifyMap X) :=
  Localization.Construction.bijective_of_corepresents weakEquivalences (hoHomotopyGroup 0) A
    F.unit (fun X => F.classifyMap X) (fun _ _ f x => F.classifyMap_comp f x) F.classifyMap_unit
    (fun X x => F.hoHomotopyGroup_map_classifyMap X x) X

/-- The bijection `[A, X] ≃ π_0 X` for a spectrum `A` with fundamental loops: a morphism `φ` of
the homotopy category of spectra goes to the image of the fundamental class under `π_0 φ`. -/
noncomputable def homotopyClassesEquiv (X : SequentialSpectrum.{u}) :
    HomotopyClasses A X ≃ X.homotopyGroup 0 :=
  (Equiv.ofBijective (F.classifyMap X) (F.classifyMap_bijective X)).symm

theorem homotopyClassesEquiv_apply (φ : HomotopyClasses A X) :
    F.homotopyClassesEquiv X φ = (hoHomotopyGroup 0).map φ F.unit := by
  obtain ⟨x, rfl⟩ := (F.classifyMap_bijective X).2 φ
  rw [F.hoHomotopyGroup_map_classifyMap]
  exact (Equiv.ofBijective (F.classifyMap X) (F.classifyMap_bijective X)).symm_apply_apply x

/-- The bijection `[A, X] ≃ π_0 X` sends the class of a map of spectra `g : A → X` to the image
of the fundamental class under `π_0 g`. -/
theorem homotopyClassesEquiv_map (g : A ⟶ X) :
    F.homotopyClassesEquiv X (toHomotopyCategory.map g) = g.homotopyGroupMap 0 F.unit :=
  F.homotopyClassesEquiv_apply _

/-- The bijection `[A, X] ≃ π_0 X` is natural in `X`. -/
theorem homotopyClassesEquiv_comp (φ : HomotopyClasses A X) (f : X ⟶ Y) :
    F.homotopyClassesEquiv Y (φ ≫ toHomotopyCategory.map f) =
      f.homotopyGroupMap 0 (F.homotopyClassesEquiv X φ) := by
  rw [F.homotopyClassesEquiv_apply, F.homotopyClassesEquiv_apply]
  exact Functor.map_comp_apply (hoHomotopyGroup 0) φ (toHomotopyCategory.map f) F.unit

end FundamentalLoops

end SequentialSpectrum
