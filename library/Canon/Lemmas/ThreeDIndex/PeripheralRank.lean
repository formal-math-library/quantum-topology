/-
The first homology of one cusp torus.
-/
import Canon.Lemmas.ThreeDIndex.EssentialRep
import Canon.Lemmas.ThreeDIndex.Gluing
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.ZMod.Basic

/-!
# The homology of a cusp

On one cusp, with `F` triangles and `V` vertices, the antisymmetric fluxes on the sides have rank
`3 F / 2`, the fluxes with all triangle sums zero rank `3 F / 2 - F + 1`, and the boundaries rank
`V - 1`.  A multiple of a cycle is a boundary only if the cycle is one.  So for a torus cusp,
where `2 V = F`, the cycles modulo boundaries are free of rank two.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The fluxes through the sides on the cusp `h`: opposite at glued sides, zero elsewhere. -/
def cuspFluxes (h : T.Cusp) : Submodule ℤ (T.Tet → Fin 4 → Fin 4 → ℤ) where
  carrier := {φ | (∀ t a, φ t a a = 0) ∧ (∀ t a, T.cuspAt t a ≠ h → ∀ b, φ t a b = 0) ∧
    ∀ f a, a ≠ (T.side (f, false)).2 →
      φ (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
        -φ (T.side (f, false)).1 a (T.side (f, false)).2}
  zero_mem' := by simp
  add_mem' := by
    rintro φ ψ ⟨h₁, h₂, h₃⟩ ⟨k₁, k₂, k₃⟩
    exact ⟨fun t a => by simp [h₁, k₁], fun t a ha b => by simp [h₂ t a ha, k₂ t a ha],
      fun f a ha => by simp [h₃ f a ha, k₃ f a ha, add_comm]⟩
  smul_mem' := by
    rintro n φ ⟨h₁, h₂, h₃⟩
    exact ⟨fun t a => by simp [h₁], fun t a ha b => by simp [h₂ t a ha],
      fun f a ha => by simp [h₃ f a ha]⟩

/-- The truncation triangles at the cusp `h`. -/
abbrev CuspTriangle (h : T.Cusp) : Type :=
  {x : T.Tet × Fin 4 // T.cuspAt x.1 x.2 = h}

/-- The vertices of the triangulation of the cusp `h`. -/
abbrev CuspPoint (h : T.Cusp) : Type :=
  {v : T.CuspVertex // CuspVertex.cusp T v = h}

/-- The sides on the cusp `h`, each named by its end in the first side of its face. -/
abbrev CuspSide (h : T.Cusp) : Type :=
  {x : T.Face × Fin 4 //
    x.2 ≠ (T.side (x.1, false)).2 ∧ T.cuspAt (T.side (x.1, false)).1 x.2 = h}

/-- The sums of a flux in the triangles at the cusp `h`. -/
def triangleSums (h : T.Cusp) :
    (T.Tet → Fin 4 → Fin 4 → ℤ) →ₗ[ℤ] T.CuspTriangle h → ℤ where
  toFun φ x := ∑ b, φ x.1.1 x.1.2 b
  map_add' φ ψ := funext fun x => by simp [sum_add_distrib]
  map_smul' n φ := funext fun x => by simp [mul_sum]

open Classical in
/-- The boundary of weights on the vertices of the cusp `h`. -/
def boundaryMap (h : T.Cusp) :
    (T.CuspPoint h → ℤ) →ₗ[ℤ] T.Tet → Fin 4 → Fin 4 → ℤ where
  toFun u := T.sideFlux (T.vertexWeight fun v => if hv : CuspVertex.cusp T v = h
    then u ⟨v, hv⟩ else 0)
  map_add' u v := by
    funext t a b
    simp only [sideFlux, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun π _ => ?_
    simp only [vertexWeight]
    split_ifs <;> ring
  map_smul' n u := by
    funext t a b
    simp only [sideFlux, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    refine sum_congr rfl fun π _ => ?_
    simp only [vertexWeight]
    split_ifs <;> ring

/-- The cycles on the cusp `h`. -/
def cuspCycles (h : T.Cusp) : Submodule ℤ (T.Tet → Fin 4 → Fin 4 → ℤ) :=
  T.cuspFluxes h ⊓ LinearMap.ker (T.triangleSums h)

variable {T}

/-- When all vertices are ideal, the cycles on a cusp are the cycles that vanish off it. -/
theorem mem_cuspCycles_iff (hi : ∀ t a, T.ideal t a) {h : T.Cusp}
    {φ : T.Tet → Fin 4 → Fin 4 → ℤ} :
    φ ∈ T.cuspCycles h ↔
      φ ∈ T.peripheralCycles ∧ ∀ t a, T.cuspAt t a ≠ h → ∀ b, φ t a b = 0 := by
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩, hs⟩
    refine ⟨⟨h₁, fun t a => ?_, h₃, fun t a _ hn => absurd (hi t a) hn⟩, h₂⟩
    by_cases ha : T.cuspAt t a = h
    · exact congrFun hs ⟨(t, a), ha⟩
    · exact sum_eq_zero fun b _ => h₂ t a ha b
  · rintro ⟨⟨h₁, h₂, h₃, -⟩, hoff⟩
    exact ⟨⟨h₁, hoff, h₃⟩, funext fun x => h₂ _ _⟩

/-- Glued triangles lie at one cusp. -/
theorem cuspAt_perm {f : T.Face} {a : Fin 4} (ha : a ≠ (T.side (f, false)).2) :
    T.cuspAt (T.side (f, true)).1 (T.perm f a) = T.cuspAt (T.side (f, false)).1 a :=
  (Quot.sound ⟨f, rfl, ha, rfl⟩).symm

open Classical in
/-- The side of a face through a vertex, as a flux on the cusp of that vertex. -/
def sideDelta (x : T.Face × Fin 4) (t : T.Tet) (a b : Fin 4) : ℤ :=
  (if (t, a, b) = ((T.side (x.1, false)).1, x.2, (T.side (x.1, false)).2) then 1 else 0) -
    if (t, a, b) = ((T.side (x.1, true)).1, T.perm x.1 x.2, (T.side (x.1, true)).2) then 1 else 0

open Classical in
/-- A side is a flux on its cusp. -/
theorem sideDelta_mem {h : T.Cusp} (x : T.CuspSide h) : sideDelta x.1 ∈ T.cuspFluxes h := by
  obtain ⟨⟨g, c⟩, hc, hh⟩ := x
  have hc' : T.perm g c ≠ (T.side (g, true)).2 :=
    (T.perm_apex g) ▸ (T.perm g).injective.ne hc
  refine ⟨fun t a => ?_, fun t a hta b => ?_, fun f a ha => ?_⟩
  · simp only [sideDelta, Prod.mk.injEq]
    rw [if_neg (fun e => hc (e.2.1.symm.trans e.2.2)),
      if_neg (fun e => hc' (e.2.1.symm.trans e.2.2)), sub_self]
  · simp only [sideDelta, Prod.mk.injEq]
    rw [if_neg (fun e => hta (by rw [e.1, e.2.1]; exact hh)),
      if_neg (fun e => hta (by rw [e.1, e.2.1]; exact (cuspAt_perm hc).trans hh)), sub_self]
  · have key : ∀ i j, ((T.side (f, i)).1, (T.side (f, i)).2) =
        ((T.side (g, j)).1, (T.side (g, j)).2) → f = g ∧ i = j := fun i j e =>
      Prod.ext_iff.1 (T.side.injective e)
    simp only [sideDelta, Prod.mk.injEq]
    rw [if_neg (fun e => by simpa using (key true false (Prod.ext e.1 e.2.2)).2),
      if_neg (c := (T.side (f, false)).1 = (T.side (g, true)).1 ∧ _)
        (fun e => by simpa using (key false true (Prod.ext e.1 e.2.2)).2)]
    by_cases hfg : f = g
    · subst hfg
      by_cases hac : a = c <;> simp [hac, (T.perm f).injective.eq_iff]
    · rw [if_neg (fun e => hfg (key true true (Prod.ext e.1 e.2.2)).1),
        if_neg (fun e => hfg (key false false (Prod.ext e.1 e.2.2)).1)]
      simp

open Classical in
/-- Twice as many as the sides on a cusp are three times the triangles. -/
theorem two_mul_card_cuspSide (h : T.Cusp) :
    2 * Fintype.card (T.CuspSide h) = 3 * Fintype.card (T.CuspTriangle h) := by
  classical
  let g (x : T.Tet × Fin 4) : ℕ := #{a | a ≠ x.2 ∧ T.cuspAt x.1 a = h}
  have h1 : Fintype.card (T.CuspSide h) = ∑ f, g (T.side (f, false)) := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun f _ => (card_filter _ _).symm
  have h2 : ∀ f, g (T.side (f, true)) = g (T.side (f, false)) := fun f => by
    refine (card_bij (fun a _ => T.perm f a) (fun a ha => ?_)
      (fun _ _ _ _ e => (T.perm f).injective e) fun b hb => ?_).symm
    · simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact ⟨(T.perm_apex f) ▸ (T.perm f).injective.ne ha.1, (cuspAt_perm ha.1).trans ha.2⟩
    · refine ⟨(T.perm f).symm b, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      have hne : (T.perm f).symm b ≠ (T.side (f, false)).2 := fun e =>
        hb.1 (by rw [← T.perm_apex f, ← e, Equiv.apply_symm_apply])
      exact ⟨hne, by rw [← cuspAt_perm hne, Equiv.apply_symm_apply, hb.2]⟩
  have h3 : ∑ x, g x = 2 * ∑ f, g (T.side (f, false)) := by
    rw [← Equiv.sum_comp T.side, Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun f _ => by rw [Fintype.sum_bool, h2]; ring
  rw [h1, ← h3, Fintype.card_subtype, card_filter, mul_sum, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  simp only [g, card_filter, Fin.sum_univ_four, ite_and]
  simp
  split_ifs <;> omega

open Classical in
/-- The fluxes on a cusp are free on its sides. -/
theorem finrank_cuspFluxes (h : T.Cusp) :
    Module.finrank ℤ (T.cuspFluxes h) = Fintype.card (T.CuspSide h) := by
  let R : T.cuspFluxes h →ₗ[ℤ] T.CuspSide h → ℤ :=
    { toFun := fun φ x => φ.1 (T.side (x.1.1, false)).1 x.1.2 (T.side (x.1.1, false)).2
      map_add' := fun φ ψ => rfl
      map_smul' := fun n φ => rfl }
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨φ, h₁, h₂, h₃⟩ hφ
    refine Subtype.ext (funext fun t => funext fun a => funext fun b => ?_)
    show φ t a b = 0
    by_cases hta : T.cuspAt t a = h
    swap
    · exact h₂ t a hta b
    by_cases hab : a = b
    · exact hab ▸ h₁ t a
    obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
    obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
    cases i
    · exact congrFun hφ ⟨(f, a), hab, hta⟩
    · obtain ⟨a, rfl⟩ := (T.perm f).surjective a
      have ha : a ≠ (T.side (f, false)).2 := fun e => hab (by rw [e, T.perm_apex])
      have h0 : φ (T.side (f, false)).1 a (T.side (f, false)).2 = 0 :=
        congrFun hφ ⟨(f, a), ha, (cuspAt_perm ha).symm.trans hta⟩
      rw [h₃ f a ha, h0, neg_zero]
  have hsurj : Function.Surjective R := by
    intro g
    refine ⟨∑ x, g x • ⟨sideDelta x.1, sideDelta_mem x⟩, funext fun y => ?_⟩
    show (∑ x, g x • (⟨sideDelta x.1, sideDelta_mem x⟩ : T.cuspFluxes h) : T.cuspFluxes h).1
      (T.side (y.1.1, false)).1 y.1.2 (T.side (y.1.1, false)).2 = g y
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single y]
    · simp only [sideDelta, Prod.mk.injEq]
      rw [if_pos trivial, if_neg]
      · ring
      · rintro ⟨e1, -, e3⟩
        simpa using T.side.injective
          (Prod.ext e1 e3 : T.side (y.1.1, false) = T.side (y.1.1, true))
    · intro x _ hxy
      simp only [sideDelta, Prod.mk.injEq]
      rw [if_neg, if_neg]
      · ring
      · rintro ⟨e1, -, e3⟩
        simpa using T.side.injective
          (Prod.ext e1 e3 : T.side (y.1.1, false) = T.side (x.1.1, true))
      · rintro ⟨e1, e2, e3⟩
        have := T.side.injective (Prod.ext e1 e3 : T.side (y.1.1, false) = T.side (x.1.1, false))
        exact hxy (Subtype.ext (Prod.ext (Prod.ext_iff.1 this).1.symm e2.symm))
    · simp
  rw [(LinearEquiv.ofBijective R ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi]

/-- Every cusp has a triangle. -/
theorem nonempty_cuspTriangle (h : T.Cusp) : Nonempty (T.CuspTriangle h) := by
  obtain ⟨x, hx⟩ := Quot.mk_surjective h
  exact ⟨⟨x, hx⟩⟩

/-- A property carried across glued sides holds at all triangles of a cusp or at none. -/
theorem forall_cuspTriangle_of_step {h : T.Cusp} {P : T.Tet × Fin 4 → Prop}
    (hP : ∀ f a, a ≠ (T.side (f, false)).2 → T.cuspAt (T.side (f, false)).1 a = h →
      (P ((T.side (f, false)).1, a) ↔ P ((T.side (f, true)).1, T.perm f a)))
    (x₀ : T.CuspTriangle h) (h₀ : P x₀.1) (x : T.CuspTriangle h) : P x.1 := by
  suffices ∀ y z, Relation.EqvGen T.VertexStep y z → T.cuspAt y.1 y.2 = h → (P y ↔ P z) from
    (this _ _ (Quot.eqvGen_exact (x₀.2.trans x.2.symm)) x₀.2).1 h₀
  intro y z hyz
  induction hyz with
  | rel y z hyz =>
    intro hy
    obtain ⟨f, ht, ha, rfl⟩ := hyz
    obtain ⟨t, a⟩ := y
    obtain rfl : t = (T.side (f, false)).1 := ht
    exact hP f a ha hy
  | refl => intro _; rfl
  | symm y z hyz ih =>
    intro hz; exact (ih ((Quot.eqvGen_sound hyz).trans hz)).symm
  | trans y z w hyz _ ih ih' =>
    intro hy; exact (ih hy).trans (ih' ((Quot.eqvGen_sound hyz).symm.trans hy))

open Classical in
/-- The cycles on a cusp have rank one more than the sides less the triangles. -/
theorem finrank_cuspCycles (h : T.Cusp) :
    Module.finrank ℤ (T.cuspCycles h) + Fintype.card (T.CuspTriangle h) =
      Fintype.card (T.CuspSide h) + 1 := by
  classical
  obtain ⟨x₀⟩ := nonempty_cuspTriangle h
  let d : T.cuspFluxes h →ₗ[ℤ] T.CuspTriangle h → ℤ := (T.triangleSums h).domRestrict _
  let s : (T.CuspTriangle h → ℤ) →ₗ[ℤ] ℤ := ∑ x, LinearMap.proj x
  have hs : ∀ g, s g = ∑ x, g x := fun g => by simp [s]
  have hδ (f : T.Face) (a : Fin 4) (ha : a ≠ (T.side (f, false)).2)
      (hh : T.cuspAt (T.side (f, false)).1 a = h) :
      d ⟨sideDelta (f, a), sideDelta_mem ⟨(f, a), ha, hh⟩⟩ =
        Pi.single ⟨((T.side (f, false)).1, a), hh⟩ 1 -
          Pi.single ⟨((T.side (f, true)).1, T.perm f a), (cuspAt_perm ha).trans hh⟩ 1 := by
    funext z
    obtain ⟨⟨t, c⟩, hz⟩ := z
    show ∑ b, sideDelta (f, a) t c b = _
    simp only [sideDelta, sum_sub_distrib, Pi.sub_apply, Pi.single_apply, Subtype.mk.injEq,
      Prod.mk.injEq, ite_and]
    congr 1 <;> split_ifs <;> simp
  have hd_sum (φ : T.cuspFluxes h) : s (d φ) = 0 := by
    obtain ⟨φ, h₁, h₂, h₃⟩ := φ
    rw [hs]
    show ∑ x : T.CuspTriangle h, ∑ b, φ x.1.1 x.1.2 b = 0
    rw [← sum_subtype ({x | T.cuspAt x.1 x.2 = h} : Finset (T.Tet × Fin 4)) (by simp)
      (fun x => ∑ b, φ x.1 x.2 b)]
    rw [sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun b _ =>
      h₂ _ _ (by simpa using hx) b]
    let g (x : T.Tet × Fin 4) : ℤ := ∑ a, φ x.1 a x.2
    have h2 : ∀ f, g (T.side (f, true)) = -g (T.side (f, false)) := fun f => by
      simp only [g]
      rw [← sum_neg_distrib, ← Equiv.sum_comp (T.perm f)]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a = (T.side (f, false)).2
      · subst ha; rw [T.perm_apex, h₁, h₁, neg_zero]
      · exact h₃ f a ha
    calc ∑ x : T.Tet × Fin 4, ∑ b, φ x.1 x.2 b = ∑ x, g x := by
          simp only [Fintype.sum_prod_type, g]
          exact sum_congr rfl fun t _ => sum_comm
      _ = 0 := by
          rw [← Equiv.sum_comp T.side, Fintype.sum_prod_type]
          exact sum_eq_zero fun f _ => by rw [Fintype.sum_bool, h2]; ring
  have hrange : LinearMap.range d = LinearMap.ker s := by
    refine le_antisymm (by rintro _ ⟨φ, rfl⟩; exact hd_sum φ) fun g hg => ?_
    let P (y : T.Tet × Fin 4) : Prop := ∀ hy : T.cuspAt y.1 y.2 = h,
      (Pi.single ⟨y, hy⟩ 1 - Pi.single x₀ 1 : T.CuspTriangle h → ℤ) ∈ LinearMap.range d
    have hall : ∀ x : T.CuspTriangle h, P x.1 := by
      refine forall_cuspTriangle_of_step (fun f a ha hh => ?_) x₀ fun _ => by simp
      have hmem := LinearMap.mem_range_self d ⟨sideDelta (f, a), sideDelta_mem ⟨(f, a), ha, hh⟩⟩
      rw [hδ f a ha hh] at hmem
      refine ⟨fun hp _ => ?_, fun hp _ => ?_⟩
      · simpa using sub_mem (hp hh) hmem
      · simpa using add_mem (hp ((cuspAt_perm ha).trans hh)) hmem
    have hg' : g = ∑ x, g x • (Pi.single x 1 - Pi.single x₀ 1 : T.CuspTriangle h → ℤ) := by
      funext z
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
      rw [← Finset.sum_mul, ← hs g, LinearMap.mem_ker.1 hg]
      simp [Pi.single_apply]
    rw [hg']
    exact sum_mem fun x _ => Submodule.smul_mem _ _ (hall x x.2)
  have hssurj : LinearMap.range s = ⊤ :=
    LinearMap.range_eq_top.2 fun z => ⟨Pi.single x₀ z, by simp [hs]⟩
  have hker : Module.finrank ℤ (LinearMap.ker s) + 1 = Fintype.card (T.CuspTriangle h) := by
    have := (LinearMap.ker s).finrank_quotient_add_finrank
    rw [(s.quotKerEquivOfSurjective (LinearMap.range_eq_top.1 hssurj)).finrank_eq,
      Module.finrank_self, Module.finrank_pi] at this
    omega
  have hd : Module.finrank ℤ (LinearMap.range d) + Module.finrank ℤ (LinearMap.ker d) =
      Module.finrank ℤ (T.cuspFluxes h) := by
    rw [← (LinearMap.quotKerEquivRange d).finrank_eq]
    exact (LinearMap.ker d).finrank_quotient_add_finrank
  have hk : Module.finrank ℤ (LinearMap.ker d) = Module.finrank ℤ (T.cuspCycles h) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun φ => ⟨φ.1.1, φ.1.2, φ.2⟩
        invFun := fun φ => ⟨⟨φ.1, φ.2.1⟩, φ.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  rw [hrange, hk, finrank_cuspFluxes] at hd
  omega

/-- A boundary on a cusp is a cycle there. -/
theorem boundaryMap_mem (hO : T.IsOrientedIdeal) {h : T.Cusp} (u : T.CuspPoint h → ℤ) :
    T.boundaryMap h u ∈ T.cuspCycles h := by
  classical
  refine (mem_cuspCycles_iff hO.1).2 ⟨peripheralBoundaries_le hO ⟨_, rfl⟩, fun t a hta b => ?_⟩
  show T.sideFlux (T.vertexWeight _) t a b = 0
  rw [sideFlux]
  refine sum_eq_zero fun π _ => ?_
  have h0 : ∀ c, T.vertexWeight (fun v => if hv : CuspVertex.cusp T v = h
      then u ⟨v, hv⟩ else 0) t a c = 0 := fun c => by
    unfold vertexWeight
    by_cases h1 : a ≠ c
    · rw [dif_pos h1]
      exact dif_neg hta
    · rw [dif_neg h1]
  simp [h0]

/-- The flux of vertex weights on the side at a vertex of an even ordering. -/
theorem boundaryMap_apply {h : T.Cusp} (u : T.CuspPoint h → ℤ) (t : T.Tet) (π : Perm (Fin 4))
    (hπ : Perm.sign π = 1) (hh : T.cuspAt t (π 0) = h) :
    T.boundaryMap h u t (π 0) (π 1) =
      u ⟨T.vertexAt ⟨(t, π 0, π 2), π.injective.ne (by decide : (0 : Fin 4) ≠ 2)⟩, hh⟩ -
        u ⟨T.vertexAt ⟨(t, π 0, π 3), π.injective.ne (by decide : (0 : Fin 4) ≠ 3)⟩, hh⟩ := by
  classical
  show T.sideFlux (T.vertexWeight _) t (π 0) (π 1) = _
  rw [sideFlux_eq _ t π hπ, vertexWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
    vertexWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))]
  exact congrArg₂ (· - ·) (dif_pos hh) (dif_pos hh)

/-- Constant weights have no boundary. -/
theorem boundaryMap_const {h : T.Cusp} (u : T.CuspPoint h → ℤ) (hu : ∀ v w, u v = u w) :
    T.boundaryMap h u = 0 := by
  classical
  funext t a b
  show T.sideFlux (T.vertexWeight _) t a b = 0
  rw [sideFlux]
  refine sum_eq_zero fun π hπ => ?_
  simp only [mem_filter, mem_univ, true_and] at hπ
  obtain ⟨-, rfl, -⟩ := hπ
  rw [vertexWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)), vertexWeight,
    dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))]
  by_cases hh : T.cuspAt t (π 0) = h
  · exact sub_eq_zero.2 (((dif_pos hh).trans (hu _ _)).trans (dif_pos hh).symm)
  · rw [dif_neg (show ¬CuspVertex.cusp T (T.vertexAt
        ⟨(t, π 0, π 2), π.injective.ne (by decide : (0 : Fin 4) ≠ 2)⟩) = h from hh),
      dif_neg (show ¬CuspVertex.cusp T (T.vertexAt
        ⟨(t, π 0, π 3), π.injective.ne (by decide : (0 : Fin 4) ≠ 3)⟩) = h from hh), sub_zero]

/-- A relation between the ends of every side holds between any two vertices of a cusp. -/
theorem rel_of_forall_side {α : Type*} {h : T.Cusp} (u : T.CuspPoint h → α)
    (hu : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 → ∀ hh : T.cuspAt t (π 0) = h,
      u ⟨T.vertexAt ⟨(t, π 0, π 2), π.injective.ne (by decide : (0 : Fin 4) ≠ 2)⟩, hh⟩ =
        u ⟨T.vertexAt ⟨(t, π 0, π 3), π.injective.ne (by decide : (0 : Fin 4) ≠ 3)⟩, hh⟩)
    (v w : T.CuspPoint h) : u v = u w := by
  suffices ∀ x : T.CuspTriangle h, ∀ c, ∀ hc : x.1.2 ≠ c,
      u ⟨T.vertexAt ⟨(x.1.1, x.1.2, c), hc⟩, x.2⟩ = u v by
    obtain ⟨w, hw⟩ := w
    obtain ⟨⟨⟨t, a, c⟩, hac⟩, rfl⟩ := Quot.mk_surjective w
    exact (this ⟨(t, a), hw⟩ c hac).symm
  have hflat (t : T.Tet) (a : Fin 4) (hh : T.cuspAt t a = h) (c d : Fin 4) (hc : a ≠ c)
      (hd : a ≠ d) :
      u ⟨T.vertexAt ⟨(t, a, c), hc⟩, hh⟩ = u ⟨T.vertexAt ⟨(t, a, d), hd⟩, hh⟩ := by
    by_cases hcd : c = d
    · subst hcd; rfl
    have hex : ∀ a c d : Fin 4, a ≠ c → a ≠ d → c ≠ d → ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧
        π 0 = a ∧ (π 2 = c ∧ π 3 = d ∨ π 2 = d ∧ π 3 = c) := by decide +kernel
    obtain ⟨π, hπ, rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := hex a c d hc hd hcd
    · exact hu t π hπ hh
    · exact (hu t π hπ hh).symm
  obtain ⟨v, hv⟩ := v
  obtain ⟨⟨⟨t₀, a₀, c₀⟩, hac₀⟩, rfl⟩ := Quot.mk_surjective v
  let P (y : T.Tet × Fin 4) : Prop := ∀ hy : T.cuspAt y.1 y.2 = h, ∀ c, ∀ hc : y.2 ≠ c,
    u ⟨T.vertexAt ⟨(y.1, y.2, c), hc⟩, hy⟩ = u ⟨T.vertexAt ⟨(t₀, a₀, c₀), hac₀⟩, hv⟩
  intro x
  refine forall_cuspTriangle_of_step (P := P) ?_ ⟨(t₀, a₀), hv⟩
    (fun _ c hc => hflat t₀ a₀ hv c c₀ hc hac₀) x x.2
  intro f a ha hh
  have hex : ∀ a b : Fin 4, a ≠ b → ∃ c, a ≠ c ∧ c ≠ b := by decide
  obtain ⟨d, had, hdb⟩ := hex a _ ha
  have he : T.vertexAt ⟨((T.side (f, false)).1, a, d), had⟩ =
      T.vertexAt ⟨((T.side (f, true)).1, T.perm f a, T.perm f d), (T.perm f).injective.ne had⟩ :=
    Quot.sound ⟨f, rfl, ha, hdb, rfl⟩
  constructor
  · intro hp hy c hc
    refine (hflat _ _ hy c (T.perm f d) hc ((T.perm f).injective.ne had)).trans ?_
    exact (congrArg u (Subtype.ext he.symm)).trans (hp hh d had)
  · intro hp hy c hc
    refine (hflat _ _ hy c d hc had).trans ?_
    exact (congrArg u (Subtype.ext he)).trans
      (hp ((cuspAt_perm ha).trans hh) (T.perm f d) ((T.perm f).injective.ne had))

open Classical in
/-- The boundaries on a cusp have rank one less than its vertices. -/
theorem finrank_range_boundaryMap (h : T.Cusp) :
    Module.finrank ℤ (LinearMap.range (T.boundaryMap h)) + 1 =
      Fintype.card (T.CuspPoint h) := by
  classical
  obtain ⟨⟨⟨t, a⟩, hta⟩⟩ := nonempty_cuspTriangle h
  have hne : a ≠ a + 1 :=
    (by decide : ∀ b : Fin 4, b ≠ b + 1) a
  let v₀ : T.CuspPoint h := ⟨T.vertexAt ⟨(t, a, a + 1), hne⟩, hta⟩
  have hconst : ∀ u, T.boundaryMap h u = 0 ↔ ∀ v, u v = u v₀ := by
    refine fun u => ⟨fun hu v => rel_of_forall_side u (fun t π hπ hh => ?_) v v₀, fun hu => ?_⟩
    · have := boundaryMap_apply u t π hπ hh
      rw [hu] at this
      exact sub_eq_zero.1 this.symm
    · exact boundaryMap_const u fun v w => (hu v).trans (hu w).symm
  have hker : Module.finrank ℤ (LinearMap.ker (T.boundaryMap h)) = 1 := by
    refine (LinearEquiv.finrank_eq ?_).trans (Module.finrank_self ℤ)
    exact
      { toFun := fun u => u.1 v₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun z => ⟨fun _ => z, (hconst _).2 fun _ => rfl⟩
        left_inv := fun u => Subtype.ext (funext fun v => ((hconst u.1).1 u.2 v).symm)
        right_inv := fun _ => rfl }
  have := (LinearMap.ker (T.boundaryMap h)).finrank_quotient_add_finrank
  rw [(LinearMap.quotKerEquivRange _).finrank_eq, hker, Module.finrank_pi] at this
  exact this

/-- **The homology of a torus cusp is free of rank two.** -/
theorem IsTorusCusped.exists_cusp_basis (hT : T.IsTorusCusped) (h : T.Cusp) :
    ∃ φ₁ φ₂ : T.Tet → Fin 4 → Fin 4 → ℤ, φ₁ ∈ T.cuspCycles h ∧ φ₂ ∈ T.cuspCycles h ∧
      (∀ φ ∈ T.cuspCycles h, ∃ a b : ℤ,
        φ - (a • φ₁ + b • φ₂) ∈ LinearMap.range (T.boundaryMap h)) ∧
      ∀ a b : ℤ, a • φ₁ + b • φ₂ ∈ LinearMap.range (T.boundaryMap h) → a = 0 ∧ b = 0 := by
  classical
  let Z := T.cuspCycles h
  let B : Submodule ℤ Z := (LinearMap.range (T.boundaryMap h)).comap Z.subtype
  have : Module.IsTorsionFree ℤ (Z ⧸ B) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun n x hx => ?_
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    obtain ⟨φ, rfl⟩ := B.mkQ_surjective x
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨u, hu⟩ := hx
    have hu' : T.boundaryMap h u = n • φ.1 := hu
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hmod : ∀ v w, (u v : ZMod n.natAbs) = u w := fun v w =>
      rel_of_forall_side (fun v => (u v : ZMod n.natAbs)) (fun t π hπ hh => by
        have h1 := boundaryMap_apply u t π hπ hh
        rw [hu', Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [← sub_eq_zero, ← Int.cast_sub, ← h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact (Int.natAbs_dvd.2 (dvd_mul_right _ _))) v w
    obtain ⟨x₀⟩ := nonempty_cuspTriangle h
    have hex : ∀ a : Fin 4, a ≠ a + 1 := by decide
    let v₀ : T.CuspPoint h := ⟨T.vertexAt ⟨(x₀.1.1, x₀.1.2, x₀.1.2 + 1), hex _⟩, x₀.2⟩
    have hdvd : ∀ v, n ∣ u v - u v₀ := fun v => by
      rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod v v₀, sub_self]
    choose w hw using hdvd
    refine ⟨w, ?_⟩
    show T.boundaryMap h w = φ.1
    have h2 : u = n • w + u v₀ • (fun _ => (1 : ℤ)) := by
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      linarith [hw v]
    have h1 : T.boundaryMap h (fun _ => 1) = 0 := boundaryMap_const _ fun _ _ => rfl
    rw [h2, map_add, map_smul, map_smul, h1, smul_zero, add_zero] at hu'
    exact smul_right_injective _ hn hu'
  have hB : Module.finrank ℤ B = Module.finrank ℤ (LinearMap.range (T.boundaryMap h)) := by
    refine (Submodule.comapSubtypeEquivOfLe ?_).finrank_eq
    rintro _ ⟨u, rfl⟩
    exact boundaryMap_mem hT.1 u
  have hrank : Module.finrank ℤ (Z ⧸ B) = 2 := by
    have h1 := B.finrank_quotient_add_finrank
    have h2 : Module.finrank ℤ Z + Fintype.card (T.CuspTriangle h) =
        Fintype.card (T.CuspSide h) + 1 := finrank_cuspCycles h
    have h3 := finrank_range_boundaryMap h
    have h4 := two_mul_card_cuspSide h
    have h5 : 2 * Fintype.card (T.CuspPoint h) = Fintype.card (T.CuspTriangle h) := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hT.2 h
    omega
  let b := Module.finBasisOfFinrankEq ℤ (Z ⧸ B) hrank
  obtain ⟨φ₁, h1⟩ := B.mkQ_surjective (b 0)
  obtain ⟨φ₂, h2⟩ := B.mkQ_surjective (b 1)
  refine ⟨φ₁.1, φ₂.1, φ₁.2, φ₂.2, fun φ hφ => ?_, fun a c hac => ?_⟩
  · refine ⟨b.repr (B.mkQ ⟨φ, hφ⟩) 0, b.repr (B.mkQ ⟨φ, hφ⟩) 1, ?_⟩
    have key : B.mkQ (⟨φ, hφ⟩ - (b.repr (B.mkQ ⟨φ, hφ⟩) 0 • φ₁ +
        b.repr (B.mkQ ⟨φ, hφ⟩) 1 • φ₂)) = 0 := by
      rw [map_sub, map_add, map_smul, map_smul, h1, h2, sub_eq_zero]
      conv_lhs => rw [← b.sum_repr (B.mkQ ⟨φ, hφ⟩), Fin.sum_univ_two]
    simpa [B] using (Submodule.Quotient.mk_eq_zero B).1 key
  · have key : B.mkQ (a • φ₁ + c • φ₂) = 0 := by
      refine (Submodule.Quotient.mk_eq_zero B).2 ?_
      simpa [B] using hac
    rw [map_add, map_smul, map_smul, h1, h2] at key
    have h3 := Fintype.linearIndependent_iff.1 b.linearIndependent ![a, c]
      (by simpa [Fin.sum_univ_two] using key)
    exact ⟨h3 0, h3 1⟩

end TuraevViro.GluedTetrahedra

end
