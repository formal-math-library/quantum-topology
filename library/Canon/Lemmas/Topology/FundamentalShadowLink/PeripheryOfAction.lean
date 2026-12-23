/-
The peripheral structure from an action with axes.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Periphery
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The peripheral structure from an action with axes

Let the deck transformations act on a space with a set of axis points whose stabilisers are
infinite cyclic and constant along each axis, such that a transformation keeping one axis fixed
moves all others and some transformation slides along each axis.  If the meridians of the pieces
generate stabilisers of axis points, the stabilisers index a peripheral structure.

## Main result

* `FundamentalShadowLink.Periphery.exists_of_action`.
-/

noncomputable section

open Set Topology MulAction

namespace FundamentalShadowLink.Periphery

universe u

variable {g : ℕ} {D : FundamentalShadowLink g} {E : Type u} [TopologicalSpace E]
  [SimplyConnectedSpace E] {p : E → D.Complement} {X : Type*}
  [MulAction (deckTransformations p) X]

/-- Two generators of one infinite cyclic group are equal or inverse. -/
theorem eq_or_eq_inv_of_zpowers {G : Type*} [Group G] {u v : G}
    (hu : ∀ n : ℤ, u ^ n = 1 → n = 0) (h : Subgroup.zpowers u = Subgroup.zpowers v) :
    u = v ∨ u = v⁻¹ :=
  ((Subgroup.zpowers_eq_zpowers_iff (mt isOfFinOrder_iff_zpow_eq_one.1
    fun ⟨n, hn, h1⟩ => hn (hu n h1))).1 h).imp_right inv_eq_iff_eq_inv.1

/-- **The peripheral structure of an action with axes.** -/
theorem exists_of_action (hp : IsCoveringMap p) (S : Set X)
    (comp : X → ConnectedComponents D.link)
    (hgen : ∀ x ∈ S, ∃ τ : deckTransformations p,
      stabilizer (deckTransformations p) x = Subgroup.zpowers τ ∧ ∀ n : ℤ, τ ^ n = 1 → n = 0)
    (hsmul : ∀ (φ : deckTransformations p), ∀ x ∈ S, φ • x ∈ S)
    (hcomp : ∀ (φ : deckTransformations p), ∀ x ∈ S, comp (φ • x) = comp x)
    (haxis : ∀ x ∈ S, ∀ y ∈ S,
      stabilizer (deckTransformations p) x = stabilizer (deckTransformations p) y →
        comp x = comp y)
    (hkeep : ∀ x ∈ S, ∀ y ∈ S, ∀ φ : deckTransformations p, φ ≠ 1 → φ • x = x →
      stabilizer (deckTransformations p) (φ • y) = stabilizer (deckTransformations p) y →
        stabilizer (deckTransformations p) x = stabilizer (deckTransformations p) y)
    (hroot : ∀ x ∈ S, ∀ (φ : deckTransformations p) (n : ℤ), n ≠ 0 → φ ^ n • x = x →
      stabilizer (deckTransformations p) (φ • x) = stabilizer (deckTransformations p) x →
        φ • x = x)
    (hslide : ∀ x ∈ S, ∃ ψ : deckTransformations p,
      stabilizer (deckTransformations p) (ψ • x) = stabilizer (deckTransformations p) x ∧ ψ • x ≠ x)
    (hmer : ∀ (L : D.PieceLift p) (e : Equiv.Perm (Fin 4)), ∃ x ∈ S,
      comp x = D.strand L.vertex (strandBetween (e 2) (e 3)) ∧
        stabilizer (deckTransformations p) x =
          Subgroup.zpowers (PieceLift.meridian hp L (e 0) (e 1)))
    (hsurj : ∀ x ∈ S, ∃ (L : D.PieceLift p) (e : Equiv.Perm (Fin 4)),
      comp x = D.strand L.vertex (strandBetween (e 2) (e 3)) ∧
        PieceLift.meridian hp L (e 0) (e 1) • x = x)
    (hdist : ∀ (L : D.PieceLift p) (k l m : Fin 4), k ≠ l → k ≠ m → l ≠ m →
      PieceLift.meridian hp L k l ≠ PieceLift.meridian hp L k m ∧
        PieceLift.meridian hp L k l ≠ (PieceLift.meridian hp L k m)⁻¹)
    (hcross : ∀ (L : D.PieceLift p) (i m : Fin 4), i ≠ m →
      PieceLift.meridian hp (PieceLift.cross hp L i) (D.gluing (L.vertex, i) i)
          (D.gluing (L.vertex, i) m) ≠ PieceLift.meridian hp L i m ∧
        PieceLift.meridian hp (PieceLift.cross hp L i) (D.gluing (L.vertex, i) i)
          (D.gluing (L.vertex, i) m) ≠ (PieceLift.meridian hp L i m)⁻¹)
    (nbhd inner : ConnectedComponents D.link → Set D.Space)
    (hnbhd : ∀ c, IsOpen (nbhd c)) (hinner : ∀ c, IsOpen (inner c))
    (hmem : ∀ y : D.link, (y : D.Space) ∈ inner (ConnectedComponents.mk y))
    (hcl : ∀ c, closure (inner c) ⊆ nbhd c)
    (hdisj : Pairwise (Function.onFun Disjoint fun c => closure (nbhd c)))
    (pt : E → X) (hptS : ∀ c x, (p x : D.Space) ∈ nbhd c → pt x ∈ S ∧ comp (pt x) = c)
    (hptloc : ∀ c x, (p x : D.Space) ∈ nbhd c → ∀ᶠ y in 𝓝 x,
      stabilizer (deckTransformations p) (pt y) = stabilizer (deckTransformations p) (pt x))
    (hptdeck : ∀ c (φ : deckTransformations p) x, (p x : D.Space) ∈ nbhd c →
      stabilizer (deckTransformations p) (φ • pt x) =
        stabilizer (deckTransformations p) (pt (φ.1 x))) :
    ∃ ι : Type u, Nonempty (D.Periphery hp ι) := by
  classical
  let G := deckTransformations p
  let ι := {H : Subgroup G // ∃ x ∈ S, stabilizer G x = H}
  choose! gen hgenz hgeninf using hgen
  have hrep : ∀ i : ι, ∃ x ∈ S, stabilizer G x = i.1 := fun i => i.2
  choose rep hrepS hrepH using hrep
  set τ : ι → G := fun i => gen (rep i)
  have hτ : ∀ i, Subgroup.zpowers (τ i) = i.1 := fun i =>
    ((hgenz _ (hrepS i)).symm).trans (hrepH i)
  have hfix : ∀ i, τ i • rep i = rep i := fun i => by
    rw [← mem_stabilizer_iff, hrepH, ← hτ]; exact Subgroup.mem_zpowers _
  have hne : ∀ i, τ i ≠ 1 := fun i h =>
    one_ne_zero (hgeninf _ (hrepS i) 1 ((zpow_one _).trans h))
  have hpm : ∀ i (u : G), (∀ n : ℤ, u ^ n = 1 → n = 0) → Subgroup.zpowers u = i.1 →
      u = τ i ∨ u = (τ i)⁻¹ := fun i u hu h =>
    eq_or_eq_inv_of_zpowers hu (h.trans (hτ i).symm)
  have hconjinf : ∀ (φ : G) i (n : ℤ), (φ * τ i * φ⁻¹) ^ n = 1 → n = 0 := fun φ i n h => by
    rw [conj_zpow, conj_eq_one_iff] at h
    exact hgeninf _ (hrepS i) n h
  have hconjz : ∀ (φ : G) i, Subgroup.zpowers (φ * τ i * φ⁻¹) = stabilizer G (φ • rep i) :=
    fun φ i => by
      rw [stabilizer_smul_eq_stabilizer_map_conj, hrepH, ← hτ, MonoidHom.map_zpowers]
      rfl
  have himage : ∀ (φ : G) i, ∃ j, φ * τ i * φ⁻¹ = τ j ∨ φ * τ i * φ⁻¹ = (τ j)⁻¹ :=
    fun φ i => ⟨⟨_, φ • rep i, hsmul _ _ (hrepS i), rfl⟩, hpm _ _ (hconjinf φ i) (hconjz φ i)⟩
  have hzeq : ∀ (u : G) i, u = τ i ∨ u = (τ i)⁻¹ → Subgroup.zpowers u = i.1 := fun u i h => by
    rcases h with rfl | rfl
    · exact hτ i
    · rw [Subgroup.zpowers_inv, hτ]
  have hshift : ∀ i, ∃ ν : G, Commute (τ i) ν ∧
      stabilizer G (ν • rep i) = stabilizer G (rep i) ∧
        ∀ n : ℤ, ν ^ n • rep i = rep i → n = 0 := fun i => by
    obtain ⟨ψ, hψ, hψne⟩ := hslide _ (hrepS i)
    have hψτ : ψ * τ i * ψ⁻¹ = τ i ∨ ψ * τ i * ψ⁻¹ = (τ i)⁻¹ :=
      hpm i _ (hconjinf ψ i) (by rw [hconjz, hψ, hrepH])
    have h2 : ψ * ψ * τ i * (ψ * ψ)⁻¹ = τ i := by
      rw [show ψ * ψ * τ i * (ψ * ψ)⁻¹ = ψ * (ψ * τ i * ψ⁻¹) * ψ⁻¹ by group]
      rcases hψτ with h | h
      · rw [h, h]
      · rw [h, ← conj_inv, h, inv_inv]
    refine ⟨ψ * ψ, (mul_inv_eq_iff_eq_mul.1 h2).symm, ?_, fun n hn => ?_⟩
    · rw [hrepH, ← hconjz (ψ * ψ) i, h2, hτ]
    · by_contra hne0
      refine hψne (hroot _ (hrepS i) ψ (2 * n) (mul_ne_zero two_ne_zero hne0) ?_ hψ)
      rwa [zpow_mul, zpow_two]
  choose ν hνc hνstab hνfree using hshift
  obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  obtain ⟨L₀, -, -⟩ := PieceLift.exists_toMap_eq hp e₀
  obtain ⟨x₀, hx₀, -, -⟩ := hmer L₀ 1
  have hidx : ∀ x ∈ S, ∀ i : ι, stabilizer G x = i.1 → comp (rep i) = comp x := fun x hx i h =>
    haxis _ (hrepS i) _ hx ((hrepH i).trans h.symm)
  refine ⟨ι, ⟨{
    comp := fun i => comp (rep i)
    mer := τ
    shift := ν
    commute_shift := hνc
    exists_conj := fun φ i => ?_
    eq_of_conj := fun i j h => ?_
    eq_of_zpow := fun i j m n r h => ?_
    zpow_mer_eq_one := fun i => hgeninf _ (hrepS i)
    mem_zpowers_of_zpow := fun i φ n h => ?_
    exists_index := fun L e => ?_
    exists_piece := fun i => ?_
    meridian_ne := fun L i k l m hkl hkm hlm h1 h2 => ?_
    meridian_cross_ne := fun L i m j him h1 h2 => ?_
    nbhd := nbhd
    inner := inner
    isOpen_nbhd := hnbhd
    isOpen_inner := hinner
    mem_inner := hmem
    closure_inner := hcl
    disjoint_nbhd := hdisj
    tube := fun x => if h : pt x ∈ S then ⟨_, pt x, h, rfl⟩ else ⟨_, x₀, hx₀, rfl⟩
    comp_tube := fun c x hx => ?_
    eventually_tube := fun c x hx => ?_
    tube_deck := fun c φ x hx => ?_ }⟩⟩
  · refine ⟨⟨_, φ • rep i, hsmul _ _ (hrepS i), rfl⟩, ?_, hpm _ _ (hconjinf φ i) (hconjz φ i)⟩
    rw [hidx _ (hsmul _ _ (hrepS i)) _ rfl, hcomp _ _ (hrepS i)]
  · refine Subtype.ext ((hrepH i).symm.trans ((hkeep _ (hrepS i) _ (hrepS j) (τ i) (hne i) (hfix i)
      ?_).trans (hrepH j)))
    rw [← hconjz, hzeq _ j h, hrepH]
  · have hn : ∀ r' : ℤ, τ i ^ m * ν i ^ n = τ i ^ r' → n = 0 := fun r' h' => hνfree i n <| by
      rw [show ν i ^ n = τ i ^ (-m + r') by rw [zpow_add, ← h']; group, ← mem_stabilizer_iff,
        hrepH, ← hτ]
      exact zpow_mem (Subgroup.mem_zpowers _) _
    rcases eq_or_ne r 0 with rfl | hr
    · exact ⟨hn 0 (by rw [h, zpow_zero, zpow_zero]), fun h => absurd rfl h⟩
    have hφ : τ j ^ r ≠ 1 := fun e => hr (hgeninf _ (hrepS j) r e)
    have hφfix : τ j ^ r • rep j = rep j := by
      rw [← mem_stabilizer_iff, hrepH, ← hτ]; exact zpow_mem (Subgroup.mem_zpowers _) _
    have hji : j = i := by
      refine Subtype.ext ((hrepH j).symm.trans ((hkeep _ (hrepS j) _ (hrepS i) (τ j ^ r) hφ hφfix
        ?_).trans (hrepH i)))
      have hc : Commute (τ i) (τ i ^ m * ν i ^ n) :=
        ((Commute.refl _).zpow_right m).mul_right ((hνc i).zpow_right n)
      rw [← hconjz, ← h, mul_inv_eq_iff_eq_mul.2 hc.eq.symm, hrepH, hτ]
    exact ⟨hn r (by rw [h, hji]), fun _ => hji⟩
  · have hn0 : n ≠ 0 := by
      rintro rfl
      exact hne i (by simpa using h.symm)
    rw [hτ, ← hrepH, mem_stabilizer_iff]
    refine hroot _ (hrepS i) φ n hn0 (h.symm ▸ hfix i) ?_
    have hc : Commute φ (τ i) := h ▸ (Commute.refl φ).zpow_right n
    rw [← hconjz, mul_inv_eq_iff_eq_mul.2 hc.eq, hτ, hrepH]
  · obtain ⟨x, hx, hxc, hxz⟩ := hmer L e
    refine ⟨⟨_, x, hx, rfl⟩, (hidx x hx _ rfl).trans hxc, hpm _ _ ?_ hxz.symm⟩
    intro n hn
    rcases eq_or_eq_inv_of_zpowers (hgeninf x hx) ((hgenz x hx).symm.trans hxz) with e' | e'
    · exact hgeninf x hx n (e' ▸ hn)
    · exact hgeninf x hx n (by rw [e', inv_zpow, hn, inv_one])
  · obtain ⟨L, e, hc, hm⟩ := hsurj _ (hrepS i)
    obtain ⟨x, hx, hxc, hxz⟩ := hmer L e
    have hinf : ∀ n : ℤ, PieceLift.meridian hp L (e 0) (e 1) ^ n = 1 → n = 0 := fun n hn => by
      rcases eq_or_eq_inv_of_zpowers (hgeninf x hx) ((hgenz x hx).symm.trans hxz) with e' | e'
      · exact hgeninf x hx n (e' ▸ hn)
      · exact hgeninf x hx n (by rw [e', inv_zpow, hn, inv_one])
    have hne1 : PieceLift.meridian hp L (e 0) (e 1) ≠ 1 := fun h =>
      one_ne_zero (hinf 1 ((zpow_one _).trans h))
    -- the meridian fixes both points, so they lie on one axis
    have hmx : PieceLift.meridian hp L (e 0) (e 1) • x = x := by
      rw [← mem_stabilizer_iff, hxz]; exact Subgroup.mem_zpowers _
    have hsame := hkeep x hx _ (hrepS i) _ hne1 hmx (by rw [hm])
    exact ⟨L, e, hc, hpm i _ hinf (hxz.symm.trans (hsame.trans (hrepH i)))⟩
  · obtain ⟨ha, hb⟩ := hdist L k l m hkl hkm hlm
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ha (h1.trans h2.symm)
    · exact hb (by rw [h1, h2, inv_inv])
    · exact hb (by rw [h1, h2])
    · exact ha (h1.trans h2.symm)
  · obtain ⟨ha, hb⟩ := hcross L i m him
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ha (h2.trans h1.symm)
    · exact hb (by rw [h1, h2])
    · exact hb (by rw [h1, h2, inv_inv])
    · exact ha (h2.trans h1.symm)
  · obtain ⟨hS', hc'⟩ := hptS c x hx
    simp only [hS', dif_pos]
    rw [← hc']
    exact hidx _ hS' _ rfl
  · filter_upwards [hptloc c x hx,
      ((hnbhd c).preimage (continuous_subtype_val.comp hp.continuous)).mem_nhds hx] with y hy hy'
    simp only [(hptS c x hx).1, (hptS c y hy').1, dif_pos]
    exact Subtype.ext hy
  · have hx' : (p (φ.1 x) : D.Space) ∈ nbhd c := by
      rw [show p (φ.1 x) = p x from congrFun φ.2 x]; exact hx
    simp only [(hptS c x hx).1, (hptS c _ hx').1, dif_pos]
    refine hpm _ _ (hconjinf φ _) ?_
    rw [hconjz, stabilizer_smul_eq_stabilizer_map_conj, hrepH, ← stabilizer_smul_eq_stabilizer_map_conj]
    exact hptdeck c φ x hx

end FundamentalShadowLink.Periphery
