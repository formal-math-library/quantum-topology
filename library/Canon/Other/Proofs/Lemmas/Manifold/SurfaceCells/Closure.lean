import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Monodromy
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Corners closed along sides, and surfaces with points far from the core

A nonempty set of corners that contains, with each corner, the other end of each of its sides
fills a connected surface. So if the surface has a point far from the core, every set of corners
in the core has a side with exactly one end in it, the group of the corners is free, and so is
the fundamental group of the surface.
-/

noncomputable section

open Set Filter Topology

namespace Canon.SurfaceCells

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace SiteNet

variable {N : SiteNet V}

/-- A nonempty set of corners closed along sides meets every point of a connected surface in a
deep cell all of whose corners it contains. -/
theorem exists_cell_of_closed (hS : IsPreconnected N.S) {P : Set V}
    (hP : ∀ p ∈ P, N.IsCorner p ∧ N.Near 6 p) (hne : P.Nonempty)
    (hclosed : ∀ p ∈ P, ∀ a b, N.Adj a b → p ∈ N.cell a ∩ N.cell b → ∀ q ∈ N.cell a ∩ N.cell b,
      N.IsCorner q → q ∈ P) :
    ∀ x ∈ N.S, ∃ a, N.Deep a ∧ x ∈ N.cell a ∧ ∀ q ∈ N.cell a, N.IsCorner q → q ∈ P := by
  let A : Set (Fin N.n) := {a | N.Deep a ∧ ∀ q ∈ N.cell a, N.IsCorner q → q ∈ P}
  have hA : ∀ p ∈ P, ∀ a, p ∈ N.cell a → a ∈ A := fun p hp a ha => by
    have hd : N.Deep a := deep_of_mem_cell (hP p hp).2 (by norm_num) ha
    exact ⟨hd, hd.corners_subset_of_closed ha (hP p hp).1 hp
      fun p hp b hab hpab _ => hclosed p hp a b hab hpab⟩
  let U : Set V := ⋃ a ∈ A, N.cell a
  have hUcl : IsClosed U := (toFinite A).isClosed_biUnion fun a _ => isClosed_cell a
  have hopen : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, y ∈ N.S → y ∈ U := by
    intro x hx
    obtain ⟨a, haA, hxa⟩ := mem_iUnion₂.1 hx
    have h1 : ∀ᶠ y in 𝓝 x, ‖y - x‖ < 1 :=
      (continuous_id.sub continuous_const).norm.continuousAt.eventually
        (Iio_mem_nhds (by simp))
    filter_upwards [eventually_cell_subset (N := N) x, h1] with y hy hyx hyS
    obtain ⟨b, hb⟩ := exists_mem_cell hyS
      (((haA.1.near_of_mem_cell hxa).add hyx.le).mono (by norm_num))
    refine mem_biUnion (x := b) ?_ hb
    rcases eq_or_ne b a with rfl | hba
    · exact haA
    by_cases hc : N.IsCorner x
    · exact hA x (haA.2 x hxa hc) b (hy b hb)
    obtain ⟨p, q, -, hpq⟩ := haA.1.exists_two_corners
      (haA.1.adj_of_not_isCorner hba ⟨hxa, hy b hb⟩ hc)
    have hp : p ∈ N.cell a ∩ N.cell b ∧ N.IsCorner p := hpq.ge (Or.inl rfl)
    exact hA p (haA.2 p hp.1.1 hp.2) b hp.1.2
  choose O hO hOo hxO using fun x hx => eventually_nhds_iff.1 (hopen x hx)
  have hsub : N.S ⊆ U := by
    intro x hx
    by_contra hxU
    obtain ⟨p, hp⟩ := hne
    obtain ⟨i, -, -, -, -, -, hpi, -, -⟩ := id (hP p hp).1
    have hpU : p ∈ U := mem_biUnion (hA p hp i hpi) hpi
    obtain ⟨y, hyS, hyO, hyU⟩ := hS (⋃ (x) (hx : x ∈ U), O x hx) Uᶜ
      (isOpen_iUnion fun x => isOpen_iUnion fun hx => hOo x hx) hUcl.isOpen_compl
      (fun y _ => (em (y ∈ U)).imp (fun h => mem_iUnion₂.2 ⟨y, h, hxO y h⟩) id)
      ⟨p, hpi.1, mem_iUnion₂.2 ⟨p, hpU, hxO p hpU⟩⟩ ⟨x, hx, hxU⟩
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hyO
    exact hyU (hO z hz y hyz hyS)
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hsub hx)
  exact ⟨a, ha.1, hxa, ha.2⟩

open scoped Classical in
/-- The corners of a set that lie on the side between two cells. -/
def endsIn (S : Finset N.CoreCorner) (a b : Fin N.n) : Finset N.CoreCorner :=
  S.filter fun p => (p : V) ∈ N.cell a ∧ (p : V) ∈ N.cell b

lemma endsIn_comm (S : Finset N.CoreCorner) (a b : Fin N.n) :
    endsIn S a b = endsIn S b a := by
  classical
  exact Finset.filter_congr fun _ _ => and_comm

/-- A set of corners that has on each side none or both of its ends fills the surface. -/
theorem exists_cell_of_forall_ne_one (hS : IsPreconnected N.S) {S : Finset N.CoreCorner}
    (hne : S.Nonempty)
    (h : ∀ a b, N.Deep a → N.Deep b → N.Adj a b → (endsIn S a b).card ≠ 1) :
    ∀ x ∈ N.S, ∃ a, N.Deep a ∧ x ∈ N.cell a ∧
      ∀ q ∈ N.cell a, N.IsCorner q → ∃ p ∈ S, (p : V) = q := by
  classical
  refine exists_cell_of_closed hS (P := {q | ∃ p ∈ S, (p : V) = q})
    (fun q ⟨p, _, hq⟩ => hq ▸ ⟨p.2.1, near_core p⟩)
    (hne.imp' Subtype.val fun p hp => ⟨p, hp, rfl⟩) ?_
  rintro _ ⟨p, hp, rfl⟩ a b hab ⟨hpa, hpb⟩ q hq hqc
  have hda : N.Deep a := deep_of_mem_cell (near_core p) (by norm_num) hpa
  have hdb : N.Deep b := deep_of_mem_cell (near_core p) (by norm_num) hpb
  obtain ⟨u, v, -, huv⟩ := hda.exists_two_corners hab
  have hpm : p ∈ endsIn S a b := Finset.mem_filter.2 ⟨hp, hpa, hpb⟩
  obtain ⟨p', hp', hne'⟩ := Finset.exists_mem_ne
    (lt_of_le_of_ne (Finset.card_pos.2 ⟨p, hpm⟩) (h a b hda hdb hab).symm) p
  rw [endsIn, Finset.mem_filter] at hp'
  have hpp : (p' : V) ≠ p := fun e => hne' (Subtype.ext e)
  have h1 : (p : V) = u ∨ (p : V) = v := huv.le ⟨⟨hpa, hpb⟩, p.2.1⟩
  have h2 : (p' : V) = u ∨ (p' : V) = v := huv.le ⟨hp'.2, p'.2.1⟩
  have h3 : q = u ∨ q = v := huv.le ⟨hq, hqc⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
    | exact ⟨p, hp, h1.trans h3.symm⟩
    | exact ⟨p', hp'.1, h2.trans h3.symm⟩
    | exact absurd (h2.trans h1.symm) hpp

/-- If the surface has a point far from the core, the group of the corners is free. -/
theorem exists_mulEquiv_freeGroup_of_far (hS : IsPreconnected N.S)
    (hfar : ∃ x ∈ N.S, ¬ N.Near 12 x) (T : N.SideSet) (hT : ∀ a b, ¬ T.rel a b) :
    ∃ n : ℕ, Nonempty (CellGroup T ≃* FreeGroup (Fin n)) := by
  classical
  have : Fintype N.CoreCorner := Fintype.ofFinite _
  refine SurfaceWord.exists_mulEquiv_freeGroup (word T) fun S hne => ?_
  by_contra! hno
  obtain ⟨x, hx, hxn⟩ := hfar
  have honce : ∀ a b, N.Deep a → N.Deep b → N.Adj a b → (endsIn S a b).card ≠ 1 := by
    intro a b ha hb hab h1
    rcases hab.1.lt_or_gt with h | h
    · exact hno ⟨(a, b), h, hab, ha, hb, hT a b⟩ ((letterCount_word T S _).trans h1)
    · rw [endsIn_comm] at h1
      exact hno ⟨(b, a), h, hab.symm, hb, ha, hT b a⟩ ((letterCount_word T S _).trans h1)
  obtain ⟨a, hd, hxa, -⟩ := exists_cell_of_forall_ne_one hS hne honce x hx
  exact hxn ((hd.near_of_mem_cell hxa).mono (by norm_num))

variable [PathConnectedSpace N.S] {x₀ : N.S}

/-- If the identity of the surface deforms into the core and some point is far from the core, the
fundamental group is free. -/
theorem isFreeGroup_fundamentalGroup_of_far (hK : N.K ⊆ N.S) (hfar : ∃ x ∈ N.S, ¬ N.Near 12 x)
    (h : C(N.S, N.K)) (hh : ((coreInclusion hK).comp h).Homotopic (ContinuousMap.id N.S)) :
    IsFreeGroup (FundamentalGroup N.S x₀) := by
  let T : N.SideSet := ⟨fun _ _ => False, fun _ _ => id⟩
  obtain ⟨Φ, hΦ, hsmall⟩ := exists_coreCharacter hK T
  obtain ⟨F, hF, -⟩ := exists_injective_hom (x₀ := x₀) hK T (fun _ => 1) (fun _ _ _ => False.elim)
    hΦ hsmall h hh
  obtain ⟨n, ⟨e⟩⟩ := exists_mulEquiv_freeGroup_of_far
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) hfar T fun _ _ => id
  let G : FundamentalGroup N.S x₀ →* FreeGroup (Fin n) := e.toMonoidHom.comp F
  have hG : Function.Injective G := e.injective.comp hF
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hG).symm

end SiteNet

end Canon.SurfaceCells
