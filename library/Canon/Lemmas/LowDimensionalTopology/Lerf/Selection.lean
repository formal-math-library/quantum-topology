/-
Among far infinite sides, two are nested with a finite difference.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FiniteSides
import Canon.Lemmas.LowDimensionalTopology.Lerf.Periodic
import Mathlib.Data.Nat.Nth
import Mathlib.Order.OrderIsoNat

/-!
# Selection of a periodic side

Let the finite parts of an infinite set of cosets of `H` lie in finite sets with at most `A` exits
inside a set `G₁`, whose finite parts lie in finite sets with at most `A'` exits.  Far infinite
sides with one pattern and increasing distance are either eventually disjoint modulo `H`, which
gives too many disjoint connected infinite sets meeting `G₁`, or nested; in the second case the
differences of consecutive ones give such sets unless one difference is finite, and then the side
is periodic.

## Main results

* `LowDimensionalTopology.exists_isPeriodicSide`: the periodic side.
-/

open scoped Classical

namespace LowDimensionalTopology

variable {K : Type*} [Group K] {S : Finset K} {ρ : ℕ} {L : Set K} {H : Subgroup K}

section Joined

variable {Y : Type*} [MulAction K Y] {Z Z' : Set Y}

/-- In a symmetric generating set the points joined to one point form a set that every proper
nonempty part leaves along a step. -/
theorem exists_step_out (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) {p : Y} (P : Set Y)
    (hmeet : (P ∩ {z | z ∈ Z ∧ Joined S Z z p}).Nonempty)
    (hnot : ¬ {z | z ∈ Z ∧ Joined S Z z p} ⊆ P) :
    ∃ s ∈ S, ∃ y ∈ P ∩ {z | z ∈ Z ∧ Joined S Z z p},
      s • y ∈ {z | z ∈ Z ∧ Joined S Z z p} ∧ s • y ∉ P := by
  obtain ⟨a, haP, ha⟩ := hmeet
  obtain ⟨b, hb, hbP⟩ := Set.not_subset.1 hnot
  by_contra hcon
  push Not at hcon
  refine hbP ((Joined.iff_of_step (P := fun z => Joined S Z z p → z ∈ P) ?_
    (ha.2.trans _ _ _ hb.2.symm)).1 (fun _ => haP) hb.2)
  intro z hz s hs hsz
  have hstep : Joined S Z z (s • z) := .rel _ _ ⟨hz, hsz, s, hs, rfl⟩
  refine ⟨fun h hj => ?_, fun h hj => ?_⟩
  · have hj' := hstep.trans _ _ _ hj
    exact hcon s hs z ⟨h hj', hz, hj'⟩ ⟨hsz, hj⟩
  · have hj' := hstep.symm.trans _ _ _ hj
    have := hcon s⁻¹ (hSinv s hs) (s • z) ⟨h hj', hsz, hj'⟩ ⟨by rwa [inv_smul_smul],
      by rwa [inv_smul_smul]⟩
    rwa [inv_smul_smul] at this

end Joined

/-- A walk inside a set joins its ends among the cosets. -/
theorem Joined.of_walk {Z : Set (K ⧸ H)} : ∀ {l : List K} {a : K}, (∀ s ∈ l, s ∈ S) →
    (∀ i, ((endPoint (l.take i) a : K) : K ⧸ H) ∈ Z) →
    Joined S Z (a : K ⧸ H) ((endPoint l a : K) : K ⧸ H)
  | [], a, _, _ => .refl _
  | s :: l, a, hl, hi =>
    Relation.EqvGen.trans _ ((s * a : K) : K ⧸ H) _
      (.rel _ _ ⟨by simpa [endPoint] using hi 0, by simpa [endPoint] using hi 1, s,
        hl s List.mem_cons_self, rfl⟩)
      (Joined.of_walk (l := l) (a := s * a) (fun t ht => hl t (List.mem_cons_of_mem s ht))
        fun i => by simpa [endPoint] using hi (i + 1))

namespace FarCut

/-- The points within `ρ` of the class. -/
def nbhd (c : FarCut S ρ L) : Set K :=
  {g | ∃ y ∈ c.cls, Near S ρ y g}

/-- The side and the class of `d` keep away from the translates of the class of `c`. -/
def Beyond (c d : FarCut S ρ L) (H : Subgroup K) : Prop :=
  ∀ y ∈ c.cls, ∀ h ∈ H, ∀ g, Near S (2 * ρ) (y * h) g → g ∉ d.cls ∧ g ∉ d.side

/-- Some translate of the point of `d` lies in the side of `c`. -/
def Below (c d : FarCut S ρ L) (H : Subgroup K) : Prop :=
  ∃ h ∈ H, d.pt * h ∈ c.side

variable {c d : FarCut S ρ L}

/-- A step out of the side starts and ends near the class. -/
theorem mem_nbhd_of_step (hρ : 1 ≤ ρ) (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (c : FarCut S ρ L) {s x : K}
    (hs : s ∈ S) (hx : x ∈ c.side) (hsx : s * x ∉ c.side) : x ∈ c.nbhd ∧ s * x ∈ c.nbhd := by
  rcases (c.isSide s hs x).1 (iff_of_true hx hsx) with ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact ⟨⟨x, h, near_refl S ρ x⟩, ⟨x, h, near_step hρ hs x⟩⟩
  · exact ⟨⟨s * x, h, (near_step hρ hs x).symm hSinv⟩, ⟨s * x, h, near_refl S ρ _⟩⟩

/-- The neighbourhood of the class is joined to the point of the cut. -/
theorem joined_pt {Z : Set (K ⧸ H)} (hZ : (QuotientGroup.mk : K → K ⧸ H) '' c.nbhd ⊆ Z) {g : K}
    (hg : g ∈ c.nbhd) : Joined S Z (g : K ⧸ H) (c.pt : K ⧸ H) := by
  have hwalk : ∀ {a b : K}, a ∈ c.cls → Near S ρ a b → Joined S Z (a : K ⧸ H) (b : K ⧸ H) := by
    rintro a b ha ⟨l, hl, hlen, rfl⟩
    exact Joined.of_walk hl fun i => hZ ⟨_, ⟨a, ha, near_endPoint_take hl hlen a i⟩, rfl⟩
  have hcls : ∀ {a b : K}, Relation.EqvGen (NearBoundary S ρ c.set) a b → a ∈ c.cls →
      Joined S Z (a : K ⧸ H) (b : K ⧸ H) := by
    intro a b hab
    induction hab with
    | rel a b hr => exact fun ha => hwalk ha hr.2.2
    | refl a => exact fun _ => .refl _
    | symm a b hab ih => exact fun hb => (ih (hb.trans _ _ _ hab.symm)).symm
    | trans a b e hab _ ih ih' => exact fun ha => (ih ha).trans _ _ _ (ih' (ha.trans _ _ _ hab))
  obtain ⟨y, hy, hn⟩ := hg
  exact ((hwalk hy hn).symm).trans _ _ _ (hcls hy c.pt_mem_cls).symm

/-- The class of a cut keeps away from the translates of a class beyond it. -/
theorem Beyond.apart (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (hcd : c.Beyond d H) {h : K} (hh : h ∈ H)
    (hL : (· * h) '' L = L) : Apart S ρ c.cls (d.translate h hL).cls := by
  rintro y hy _ hw
  rw [cls_translate] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  have hno : ¬ Near S ρ y (z * h) := fun hn => (hcd y hy h⁻¹ (inv_mem hh) z
    (by simpa using (hn.mul_right h⁻¹).mono (r' := 2 * ρ) (by omega))).1 hz
  exact ⟨hno, fun hn => hno (hn.symm hSinv)⟩

/-- Near the class of a cut beyond, the side is that of the point of that cut. -/
theorem Beyond.mul_mem_side_iff (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (hcd : c.Beyond d H) {h : K}
    (hh : h ∈ H) (hL : (· * h) '' L = L) {g : K} (hg : g ∈ d.nbhd) :
    g * h ∈ c.side ↔ d.pt * h ∈ c.side := by
  obtain ⟨w, hw, hn⟩ := hg
  obtain ⟨l, hl, hlen, he⟩ := hn.mul_right h
  rw [← he, c.isSide.mem_iff_of_walk hl ?_]
  · exact mem_side_iff (hcd.apart hSinv hh hL)
      (show w * h ∈ (d.translate h hL).cls by rw [cls_translate]; exact ⟨w, hw, rfl⟩)
  · intro i hi
    have hq := ((near_endPoint_take hl hlen (w * h) i).mul_right h⁻¹).symm hSinv
    exact (hcd _ hi h⁻¹ (inv_mem hh) w (by simpa using hq.mono (r' := 2 * ρ) (by omega))).1 hw

/-- Near the translates of the class is outside a side beyond it. -/
theorem Beyond.notMem_side (hcd : c.Beyond d H) {g h : K} (hg : g ∈ c.nbhd) (hh : h ∈ H) :
    g * h ∉ d.side := by
  obtain ⟨y, hy, hn⟩ := hg
  exact (hcd y hy h hh _ ((hn.mul_right h).mono (by omega))).2

/-- The neighbourhoods of the classes differ modulo the subgroup. -/
theorem Beyond.notMem_nbhd (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (hcd : c.Beyond d H) {g h : K}
    (hg : g ∈ c.nbhd) (hh : h ∈ H) : g * h ∉ d.nbhd := by
  rintro ⟨w, hw, hn⟩
  obtain ⟨y, hy, hn'⟩ := hg
  exact (hcd y hy h hh w (((hn'.mul_right h).trans (hn.symm hSinv)).mono (by omega))).1 hw

variable (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g)
  (hne : L.Nonempty) (hρ : 1 ≤ ρ) (hSinv : ∀ s ∈ S, s⁻¹ ∈ S)
  (hL : ∀ h ∈ H, (· * h) '' L = L)
include hgen hne hρ hSinv hL

/-- A translate of a point in the side takes the whole side with it. -/
theorem Beyond.mul_mem_side (hcd : c.Beyond d H) {h : K} (hh : h ∈ H) (hp : d.pt * h ∈ c.side)
    {z : K} (hz : z ∈ d.side) : z * h ∈ c.side :=
  side_subset hgen hne hρ (c' := d.translate h (hL h hh)) (hcd.apart hSinv hh (hL h hh)) hp
    ⟨z, hz, rfl⟩

/-- Without a translate of the point in the side, the sides differ modulo the subgroup. -/
theorem Beyond.notMem_side_of_not_below (hcd : c.Beyond d H) (hnb : ¬ c.Below d H) {x h : K}
    (hx : x ∈ c.side) (hh : h ∈ H) : x * h ∉ d.side := by
  intro hxh
  have hi : h⁻¹ ∈ H := inv_mem hh
  rcases subset_or_subset_or_disjoint hgen hne hρ (c' := d.translate h⁻¹ (hL _ hi))
    (hcd.apart hSinv hi (hL _ hi)) with ⟨hp, -⟩ | ⟨⟨z, hz, he⟩, -⟩ | hd
  · exact hnb ⟨h⁻¹, hi, hp⟩
  · refine hcd.notMem_side (g := c.pt) ⟨c.pt, c.pt_mem_cls, near_refl S ρ _⟩ hh ?_
    simp only [← he, inv_mul_cancel_right]
    exact hz
  · exact Set.disjoint_left.1 hd hx ⟨x * h, hxh, by simp⟩

/-- Being below is transitive along cuts beyond one another. -/
theorem Beyond.below_trans {e : FarCut S ρ L} (hcd : c.Beyond d H) (h₁ : c.Below d H)
    (h₂ : d.Below e H) : c.Below e H := by
  obtain ⟨h, hh, hp⟩ := h₁
  obtain ⟨h', hh', hp'⟩ := h₂
  exact ⟨h' * h, mul_mem hh' hh, by
    simpa [mul_assoc] using hcd.mul_mem_side hgen hne hρ hSinv hL hh hp hp'⟩

/-- The rest of the side outside the translates of a side beyond is periodic if it is finite. -/
theorem isPeriodicSide_of_finite {A : ℕ} {Ω Ω' : Set (K ⧸ H)}
    (hΩ : Ω.Finite) (hA : (exits S Ω).ncard ≤ A) (hset : c.set = QuotientGroup.mk ⁻¹' Ω)
    (hΩ' : Ω'.Finite) (hA' : (exits S Ω').ncard ≤ A) (hset' : d.set = QuotientGroup.mk ⁻¹' Ω')
    (heq : c.pattern H ((2 * A + 3) * ρ) = d.pattern H ((2 * A + 3) * ρ))
    (hcd : c.Beyond d H) {h : K} (hh : h ∈ H) (hp : d.pt * h ∈ c.side)
    (hfin : ((QuotientGroup.mk : K → K ⧸ H) ''
      {x | x ∈ c.side ∧ ∀ h ∈ H, x * h ∉ d.side}).Finite) :
    (c.stab H).FG ∧ IsPeriodicSide S (c.stab H) (c.pt⁻¹ * d.pt * h) c.side := by
  have hi : ∀ h ∈ H, (· * h) '' c.set = c.set := fun h hh => by
    rw [hset, image_mul_right_preimage Ω hh]
  have hi' : ∀ h ∈ H, (· * h) '' d.set = d.set := fun h hh => by
    rw [hset', image_mul_right_preimage Ω' hh]
  have b := ncard_image_le_exits S hΩ (hset ▸ c.cls_subset_boundary)
  have b' := ncard_image_le_exits S hΩ' (hset' ▸ d.cls_subset_boundary)
  obtain ⟨hside, hstab⟩ := exists_translation hgen hρ hSinv hi b.1 (b.2.trans hA) hi' b'.1
    (b'.2.trans hA') heq
  set k := c.pt⁻¹ * d.pt
  have hEk : ∀ z, z * (k * h) * h⁻¹ ∈ d.side ↔ z ∈ c.side := fun z => by
    rw [hside, show z * (k * h) * h⁻¹ = z * k by simp [mul_assoc]]
    exact (mul_left_injective k).mem_set_image
  have hsub : ∀ z, z * h⁻¹ ∈ d.side → z ∈ c.side := fun z hz => by
    simpa using hcd.mul_mem_side hgen hne hρ hSinv hL hh hp hz
  have hback : ∀ z, z * h⁻¹ ∈ d.side → z * (k * h)⁻¹ ∈ c.side := fun z hz => by
    rw [← hEk]
    simpa [mul_assoc] using hz
  have hclosure : Subgroup.closure (S : Set K) = ⊤ := by
    refine top_le_iff.1 fun g _ => ?_
    obtain ⟨l, hl, rfl⟩ := hgen g
    suffices ∀ (l : List K) (a : K), (∀ s ∈ l, s ∈ S) → a ∈ Subgroup.closure (S : Set K) →
        endPoint l a ∈ Subgroup.closure (S : Set K) from this l 1 hl (one_mem _)
    intro l
    induction l with
    | nil => exact fun a _ ha => ha
    | cons s l ih =>
      exact fun a hl ha => ih _ (fun t ht => hl t (List.mem_cons_of_mem s ht))
        (mul_mem (Subgroup.subset_closure (hl s List.mem_cons_self)) ha)
  refine ⟨fg_stab hi hSinv b.1 (b.2.trans hA), ?_⟩
  refine
    { closure_eq_top := hclosure
      symm_mem := hSinv
      mul_stabilizer_mem := fun g hg u hu => by
        rw [← side_mul_stab hgen hne hi hL hu]
        exact ⟨g, hg, rfl⟩
      mul_period_mem := fun g hg => hsub _ ((hEk g).2 hg)
      step_mem := ?_, proper := ?_, conj_mem := ?_, cover := ?_ }
  · intro s hs g hg
    have hin := (hEk g).2 hg
    by_contra hout
    exact hcd.notMem_side (c.mem_nbhd_of_step hρ hSinv hs (hsub _ hin) hout).1 (inv_mem hh) hin
  · obtain ⟨-, s, hs, hsp⟩ := d.pt_mem
    by_cases hpd : d.pt ∈ d.side
    · refine ⟨s * d.pt * h, (hcd.mul_mem_side_iff hSinv hh (hL h hh)
        ⟨d.pt, d.pt_mem_cls, near_step hρ hs _⟩).2 hp, fun hz => ?_⟩
      have hcr := (d.isSide s hs d.pt).2 (Or.inl ⟨d.pt_mem.1, hsp, d.pt_mem_cls⟩)
      exact hcr.1 hpd (by simpa [mul_assoc] using (hEk _).2 hz)
    · refine ⟨d.pt * h, hp, fun hz => hpd ?_⟩
      simpa [mul_assoc] using (hEk _).2 hz
  · intro u hu
    have hw : k⁻¹ * u * k ∈ d.stab H := (hstab _).2 (by simpa [mul_assoc] using hu)
    have hv : (k * h)⁻¹ * u * (k * h) ∈ H := by
      convert mul_mem (mul_mem (inv_mem hh) (d.stab_le H hw)) hh using 1
      simp [mul_assoc]
    have hz : d.pt * h ∈ c.side := hp
    obtain ⟨x, hx⟩ : c.side.Nonempty := ⟨_, hz⟩
    refine mem_stab_of_mem_side hgen hne hρ hi hL hv (hsub _ ((hEk x).2 hx)) (hsub _ ?_)
    have hxu : x * u ∈ c.side := by
      rw [← side_mul_stab hgen hne hi hL hu]
      exact ⟨x, hx, rfl⟩
    convert (hEk _).2 hxu using 1
    group
  · choose rep hrep hmk using fun q : hfin.toFinset => hfin.mem_toFinset.1 q.2
    refine ⟨Set.range rep, Set.finite_range rep, fun g hg => ?_⟩
    by_cases hgD : ∀ h ∈ H, g * h ∉ d.side
    · set q : hfin.toFinset := ⟨(g : K ⧸ H), hfin.mem_toFinset.2 ⟨g, ⟨hg, hgD⟩, rfl⟩⟩
      have hu : g⁻¹ * rep q ∈ H := QuotientGroup.eq.1 (hmk q).symm
      exact ⟨g⁻¹ * rep q, mem_stab_of_mem_side hgen hne hρ hi hL hu hg
        (by simpa using (hrep q).1), Or.inl ⟨q, by simp⟩⟩
    · push Not at hgD
      obtain ⟨h', hh', hgh⟩ := hgD
      have hgh' : g * (h' * h) * h⁻¹ ∈ d.side := by simpa [mul_assoc] using hgh
      refine ⟨h' * h, mem_stab_of_mem_side hgen hne hρ hi hL (mul_mem hh' hh) hg
        (hsub _ hgh'), Or.inr (hback _ hgh')⟩

end FarCut

/-- Points are joined to one of two hubs, if those where a walk leaves a part are. -/
theorem joined_hubs (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g)
    {Z : Set (K ⧸ H)} {D : Set K} (hD : (QuotientGroup.mk : K → K ⧸ H) '' D ⊆ Z) (p : K)
    {b : K ⧸ H} (hleave : ∀ x ∈ D, ∀ s ∈ S, s * x ∉ D →
      Joined S Z (x : K ⧸ H) (p : K ⧸ H) ∨ Joined S Z (x : K ⧸ H) b) {x : K} (hx : x ∈ D) :
    Joined S Z (x : K ⧸ H) (p : K ⧸ H) ∨ Joined S Z (x : K ⧸ H) b := by
  obtain ⟨l, hl, he⟩ := FarCut.exists_walk hgen x p
  induction l generalizing x with
  | nil => exact Or.inl (he ▸ .refl _)
  | cons s l ih =>
    by_cases hsx : s * x ∈ D
    · have hstep : Joined S Z (x : K ⧸ H) ((s * x : K) : K ⧸ H) :=
        .rel _ _ ⟨hD ⟨x, hx, rfl⟩, hD ⟨_, hsx, rfl⟩, s, hl s List.mem_cons_self, rfl⟩
      exact (ih hsx (fun t ht => hl t (List.mem_cons_of_mem s ht)) he).imp
        (hstep.trans _ _ _) (hstep.trans _ _ _)
    · exact hleave x hx s (hl s List.mem_cons_self) hsx

/-- **The periodic side.** -/
theorem exists_isPeriodicSide (hS : IsSimplyConnectedWithin S ρ) (hSinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g) (hρ : 1 ≤ ρ) (hH : H.FG)
    {G G₁ : Set (K ⧸ H)} {A A' : ℕ} (hG : G.Infinite)
    (hswallow : ∀ F : Finset (K ⧸ H), ↑F ⊆ G →
      ∃ Ω : Set (K ⧸ H), Ω.Finite ∧ ↑F ⊆ Ω ∧ Ω ⊆ G₁ ∧ (exits S Ω).ncard ≤ A)
    (hswallow₁ : ∀ F : Finset (K ⧸ H), ↑F ⊆ G₁ →
      ∃ Ω : Set (K ⧸ H), Ω.Finite ∧ ↑F ⊆ Ω ∧ (exits S Ω).ncard ≤ A') :
    ∃ U : Subgroup K, U ≤ H ∧ U.FG ∧ ∃ (k : K) (E : Set K), IsPeriodicSide S U k E := by
  obtain ⟨L, hlink, h1, hL, hLfin⟩ := exists_base hSinv hgen hH
  have hne : L.Nonempty := ⟨1, h1⟩
  choose Ω hΩ hΩG hA c hset hfar hinf using fun R =>
    exists_far_infinite_side hS hSinv hgen hρ hlink hne hL hLfin hG hswallow R
  have hcls : ∀ R, ((QuotientGroup.mk : K → K ⧸ H) '' (c R).cls).Finite := fun R =>
    (ncard_image_le_exits S (hΩ R) (hset R ▸ (c R).cls_subset_boundary)).1
  choose r hr using fun R => (c R).exists_radius hgen hne hL (hcls R)
  -- distances increasing fast
  let g : ℕ → ℕ := fun n => n.rec 0 fun _ R => R + r R + 2 * ρ + 1
  have hmono : StrictMono g := strictMono_nat_of_lt_succ fun n => by
    show g n < g n + r (g n) + 2 * ρ + 1
    omega
  have hbeyond : ∀ {m n}, m < n → (c (g m)).Beyond (c (g n)) H := by
    intro m n hmn y hy h hh z hz
    obtain ⟨x, hx, hn⟩ := hr (g m) y hy h hh
    have hle : r (g m) + 2 * ρ ≤ g n := by
      have : g (m + 1) ≤ g n := hmono.monotone (show m + 1 ≤ n by omega)
      change g m + r (g m) + 2 * ρ + 1 ≤ g n at this
      omega
    exact ⟨fun hzc => (hfar (g n)).mono hle x hx z hzc (hn.trans hz),
      (c (g n)).notMem_side_of_near (hfar (g n)) hle hx (hn.trans hz)⟩
  -- one pattern, and nested or pairwise apart
  obtain ⟨P, hP⟩ : ∃ P, {n | (c (g n)).pattern H ((2 * A + 3) * ρ) = P}.Infinite := by
    by_contra hcon
    push Not at hcon
    refine Set.infinite_univ (((FarCut.finite_range_pattern (S := S) (ρ := ρ) (L := L) H
      ((2 * A + 3) * ρ)).biUnion fun P _ => hcon P).subset fun n _ => ?_)
    exact Set.mem_biUnion ⟨c (g n), rfl⟩ rfl
  obtain ⟨e, he⟩ := exists_increasing_or_nonincreasing_subseq'
    (fun m n : ℕ => (c (g m)).Below (c (g n)) H)
    (Nat.nth fun n => (c (g n)).pattern H ((2 * A + 3) * ρ) = P)
  set ν : ℕ → ℕ := fun i => Nat.nth (fun n => (c (g n)).pattern H ((2 * A + 3) * ρ) = P) (e i)
  have hν : ∀ {i j}, i < j → ν i < ν j := fun hij => Nat.nth_strictMono hP (e.strictMono hij)
  set d : ℕ → FarCut S ρ L := fun i => c (g (ν i))
  have hd : ∀ {i j}, i < j → (d i).Beyond (d j) H := fun hij => hbeyond (hν hij)
  have hpat : ∀ i, (d i).pattern H ((2 * A + 3) * ρ) = P := fun i =>
    Nat.nth_mem_of_infinite hP (e i)
  have hpt : ∀ i, ((d i).pt : K ⧸ H) ∈ G₁ := fun i => hΩG (g (ν i))
    (show (d i).pt ∈ QuotientGroup.mk ⁻¹' Ω (g (ν i)) from hset (g (ν i)) ▸ (d i).pt_mem.1)
  have hnb : ∀ i, (d i).pt ∈ (d i).nbhd := fun i => ⟨_, (d i).pt_mem_cls, near_refl S ρ _⟩
  rcases he with hchain | hanti
  · -- nested: the differences
    have hchain' : ∀ {i j}, i < j → (d i).Below (d j) H := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => exact hchain i
      | succ j hj ih => exact (hd hj).below_trans hgen hne hρ hSinv hL ih (hchain j)
    let D : ℕ → Set K := fun i => {x | x ∈ (d i).side ∧ ∀ h ∈ H, x * h ∉ (d (i + 1)).side}
    by_cases hfin : ∃ i, ((QuotientGroup.mk : K → K ⧸ H) '' D i).Finite
    · obtain ⟨i, hi⟩ := hfin
      obtain ⟨h, hh, hp⟩ := hchain' (Nat.lt_succ_self i)
      obtain ⟨hfg, hper⟩ := FarCut.isPeriodicSide_of_finite hgen hne hρ hSinv hL (hΩ _) (hA _)
        (hset _) (hΩ _) (hA _) (hset _) ((hpat i).trans (hpat (i + 1)).symm)
        (hd (Nat.lt_succ_self i)) hh hp hi
      exact ⟨_, (d i).stab_le H, hfg, _, _, hper⟩
    push Not at hfin
    let Z : ℕ → Set (K ⧸ H) := fun i =>
      QuotientGroup.mk '' ((d i).nbhd ∪ (d (i + 1)).nbhd ∪ D i)
    have hdisj : ∀ {i j}, i + 2 ≤ j → Disjoint (Z i) (Z j) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      obtain ⟨h, hh, rfl⟩ : ∃ h ∈ H, y = x * h :=
        ⟨x⁻¹ * y, QuotientGroup.eq.1 hxy.symm, by simp⟩
      obtain ⟨h', hh', hp'⟩ := hchain' (show i + 1 < j by omega)
      rcases hx with (hx | hx) | ⟨hxi, hxout⟩
      · rcases hy with (hy | hy) | ⟨hy, -⟩
        · exact (hd (show i < j by omega)).notMem_nbhd hSinv hx hh hy
        · exact (hd (show i < j + 1 by omega)).notMem_nbhd hSinv hx hh hy
        · exact (hd (show i < j by omega)).notMem_side hx hh hy
      · rcases hy with (hy | hy) | ⟨hy, -⟩
        · exact (hd (show i + 1 < j by omega)).notMem_nbhd hSinv hx hh hy
        · exact (hd (show i + 1 < j + 1 by omega)).notMem_nbhd hSinv hx hh hy
        · exact (hd (show i + 1 < j by omega)).notMem_side hx hh hy
      · rcases hy with (hy | hy) | ⟨hy, -⟩
        · exact hxout _ (mul_mem hh hh') (mul_assoc x h h' ▸
            ((hd (show i + 1 < j by omega)).mul_mem_side_iff hSinv hh' (hL _ hh') hy).2 hp')
        · obtain ⟨h'', hh'', hp''⟩ := hchain' (show i + 1 < j + 1 by omega)
          exact hxout _ (mul_mem hh hh'') (mul_assoc x h h'' ▸
            ((hd (show i + 1 < j + 1 by omega)).mul_mem_side_iff hSinv hh'' (hL _ hh'') hy).2
              hp'')
        · exact hxout _ (mul_mem hh hh') (mul_assoc x h h' ▸
            (hd (show i + 1 < j by omega)).mul_mem_side hgen hne hρ hSinv hL hh' hp' hy)
    have hhub : ∀ i, ∀ z ∈ Z i, Joined S (Z i) z ((d i).pt : K ⧸ H) ∨
        Joined S (Z i) z ((d (i + 1)).pt : K ⧸ H) := by
      intro i
      have h₀ : (QuotientGroup.mk : K → K ⧸ H) '' (d i).nbhd ⊆ Z i :=
        Set.image_mono fun x hx => Or.inl (Or.inl hx)
      have h₁ : (QuotientGroup.mk : K → K ⧸ H) '' (d (i + 1)).nbhd ⊆ Z i :=
        Set.image_mono fun x hx => Or.inl (Or.inr hx)
      rintro _ ⟨x, (hx | hx) | hx, rfl⟩
      · exact Or.inl (FarCut.joined_pt h₀ hx)
      · exact Or.inr (FarCut.joined_pt h₁ hx)
      refine joined_hubs hgen (Set.image_mono fun x hx => Or.inr hx) _ (fun x hx s hs hsx => ?_) hx
      by_cases hsi : s * x ∈ (d i).side
      · obtain ⟨h, hh, hsh⟩ : ∃ h ∈ H, s * x * h ∈ (d (i + 1)).side := by
          by_contra hcon
          exact hsx ⟨hsi, fun h hh hm => hcon ⟨h, hh, hm⟩⟩
        have hn := ((d (i + 1)).mem_nbhd_of_step hρ hSinv (hSinv s hs) hsh
          (by simpa [mul_assoc] using hx.2 h hh)).2
        rw [show s⁻¹ * (s * x * h) = x * h by simp [mul_assoc]] at hn
        rw [← QuotientGroup.mk_mul_of_mem x hh]
        exact Or.inr (FarCut.joined_pt h₁ hn)
      · exact Or.inl (FarCut.joined_pt h₀ ((d i).mem_nbhd_of_step hρ hSinv hs hx.1 hsi).1)
    -- the infinite component of each difference
    have hW : ∀ i, ∃ p, p ∈ Z i ∧ p ∈ G₁ ∧ {z | z ∈ Z i ∧ Joined S (Z i) z p}.Infinite := by
      intro i
      have hZ : (Z i).Infinite := (hfin i).mono (Set.image_mono fun x hx => Or.inr hx)
      have hor := Set.infinite_union.1 (hZ.mono fun z hz => show z ∈
        {z | z ∈ Z i ∧ Joined S (Z i) z ((d i).pt : K ⧸ H)} ∪
          {z | z ∈ Z i ∧ Joined S (Z i) z ((d (i + 1)).pt : K ⧸ H)} from
        (hhub i z hz).imp (⟨hz, ·⟩) (⟨hz, ·⟩))
      rcases hor with h | h
      · exact ⟨_, ⟨_, Or.inl (Or.inl (hnb i)), rfl⟩, hpt i, h⟩
      · exact ⟨_, ⟨_, Or.inl (Or.inr (hnb (i + 1))), rfl⟩, hpt (i + 1), h⟩
    choose p hpZ hpG hWinf using hW
    have := card_le_of_crossing S hswallow₁ (ι := Fin (A' + 1))
      (fun i => {z | z ∈ Z (2 * i) ∧ Joined S (Z (2 * i)) z (p (2 * i))})
      (fun i j hij => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact (hdisj (show 2 * (i : ℕ) + 2 ≤ 2 * j by omega)).mono (fun _ h => h.1) fun _ h => h.1
        · exact ((hdisj (show 2 * (j : ℕ) + 2 ≤ 2 * i by omega)).mono (fun _ h => h.1)
            fun _ h => h.1).symm)
      (fun i => ⟨p (2 * i), ⟨hpZ _, .refl _⟩, hpG _⟩) (fun i => hWinf _)
      (fun i => exists_step_out hSinv)
    simp at this
  · -- pairwise disjoint sides
    exfalso
    let Z : ℕ → Set (K ⧸ H) := fun i => QuotientGroup.mk '' ((d i).side ∪ (d i).nbhd)
    have hnot : ∀ {i j}, i < j → ¬ (d i).Below (d j) H := fun hij => hanti _ _ hij
    have hdisj : ∀ {i j}, i < j → Disjoint (Z i) (Z j) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      obtain ⟨h, hh, rfl⟩ : ∃ h ∈ H, y = x * h :=
        ⟨x⁻¹ * y, QuotientGroup.eq.1 hxy.symm, by simp⟩
      rcases hx with hx | hx
      · rcases hy with hy | hy
        · exact (hd hij).notMem_side_of_not_below hgen hne hρ hSinv hL (hnot hij) hx hh hy
        · have := ((hd hij).mul_mem_side_iff hSinv (inv_mem hh) (hL _ (inv_mem hh)) hy).1
            (by simpa using hx)
          exact hnot hij ⟨_, inv_mem hh, this⟩
      · rcases hy with hy | hy
        · exact (hd hij).notMem_side hx hh hy
        · exact (hd hij).notMem_nbhd hSinv hx hh hy
    have hhub : ∀ i, ∀ z ∈ Z i, Joined S (Z i) z ((d i).pt : K ⧸ H) := by
      intro i
      have h₀ : (QuotientGroup.mk : K → K ⧸ H) '' (d i).nbhd ⊆ Z i :=
        Set.image_mono fun x hx => Or.inr hx
      rintro _ ⟨x, hx | hx, rfl⟩
      · exact (joined_hubs hgen (Set.image_mono fun x hx => Or.inl hx) (d i).pt
          (b := ((d i).pt : K ⧸ H)) (fun x hx s hs hsx => Or.inl
            (FarCut.joined_pt h₀ ((d i).mem_nbhd_of_step hρ hSinv hs hx hsx).1)) hx).elim id id
      · exact FarCut.joined_pt h₀ hx
    have := card_le_of_crossing S hswallow₁ (ι := Fin (A' + 1))
      (fun i => {z | z ∈ Z i ∧ Joined S (Z i) z ((d i).pt : K ⧸ H)})
      (fun i j hij => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact (hdisj h).mono (fun _ h => h.1) fun _ h => h.1
        · exact ((hdisj h).mono (fun _ h => h.1) fun _ h => h.1).symm)
      (fun i => ⟨_, ⟨⟨_, Or.inr (hnb _), rfl⟩, .refl _⟩, hpt _⟩)
      (fun i => (hinf (g (ν i))).mono fun z hz => ⟨Set.image_mono Set.subset_union_left hz,
        hhub _ z (Set.image_mono Set.subset_union_left hz)⟩)
      (fun i => exists_step_out hSinv)
    simp at this

end LowDimensionalTopology
