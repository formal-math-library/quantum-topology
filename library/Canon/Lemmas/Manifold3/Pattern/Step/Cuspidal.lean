/-
Free abelian subgroups of rank two come from cusps of the children.
-/
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Extension
import Canon.Lemmas.Manifold3.Pattern.Step.CuspCriteria
import Canon.Lemmas.Manifold3.Pattern.SurfacePattern

/-!
# Tori come from cusps of the children

A piece has three kinds of cusps: free abelian subgroups of rank two of its group, elements that
fix two faces, and ideal vertices.  When such subgroups act freely on the faces, an element fixes at
most two faces, and each kind of cusp is seen in the child at a vertex, the free abelian subgroups
of rank two of the reflection group meet the vertex group in cuspidal elements only.  The proof
takes a combination of a pair of generators that lies in the Coxeter group, conjugates it into an
infinite dihedral subgroup, and retracts its centraliser onto the faces at the vertex.

## Main definitions

* `Manifold3.Pattern.TreeOfPieces.FixesPair`: an element fixes two nonadjacent faces of a child.
* `Manifold3.Pattern.TreeOfPieces.HasCuspPair`: two parent faces are sides of a cusp of the parent.

## Main results

* `Manifold3.Pattern.TreeOfPieces.cuspidal_of_cusps`: the condition on tori.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Function SemidirectProduct

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

open CoxeterExtension

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G K] [MulAction G N] {σ : F → F → F → SignType}
  (𝒯 : TreeOfPieces G D σ V K N) (hD : IsInvariant G D)

/-- The element fixes two nonadjacent faces of the child at the vertex. -/
def FixesPair (x : V) (g : G) : Prop :=
  ∃ a b : 𝒯.Child x, a ≠ b ∧ ¬(𝒯.childGraph x).Adj a b ∧
    Sum.map (g • ·) (g • ·) a.1 = a.1 ∧ Sum.map (g • ·) (g • ·) b.1 = b.1

variable (G D) in
/-- The two faces are not adjacent and are sides of one cusp: a nontrivial element fixes both, or
they are opposite at an ideal vertex. -/
def HasCuspPair (u v : F) : Prop :=
  u ≠ v ∧ ¬D.Adj u v ∧ ((∃ g : G, g ≠ 1 ∧ g • u = u ∧ g • v = v) ∨
    ∃ b d, b ≠ d ∧ ¬D.Adj b d ∧ D.Adj u b ∧ D.Adj u d ∧ D.Adj v b ∧ D.Adj v d)

variable {𝒯}

/-- Without torsion an integral power is trivial only for the exponent zero. -/
theorem eq_zero_of_zpow (htf : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1) {g : G} (hg : g ≠ 1)
    {i : ℤ} (hi : g ^ i = 1) : i = 0 := by
  by_contra h
  refine hg (htf g i.natAbs (Int.natAbs_ne_zero.2 h) ?_)
  rcases Int.natAbs_eq i with e | e <;> rw [e] at hi
  · rwa [zpow_natCast] at hi
  · rwa [zpow_neg, inv_eq_one, zpow_natCast] at hi

/-- An element that fixes two nonadjacent faces of the child is cuspidal. -/
theorem isCuspidal_incl_of_fixesPair {x : V} {g : G} (hgx : g • x = x) (hg : g ≠ 1)
    (h : 𝒯.FixesPair x g) : 𝒯.IsCuspidal hD x (incl hD g) := by
  obtain ⟨a, b, hab, hadj, ha, hb⟩ := h
  exact 𝒯.isCuspidal_of_fixed_faces hD ⟨g, hgx⟩ hab hadj (Subtype.ext ha) (Subtype.ext hb)
    fun i hi => eq_zero_of_zpow 𝒯.torsionFree hg (by simpa using congrArg Subtype.val hi)

/-- When a cusp of the parent is seen in the child, what is written in the reflections in its two
sides is cuspidal. -/
theorem isCuspidal_inl_of_pair {x : V}
    (hpair : ∀ k k', 𝒯.kv k = x → 𝒯.kv k' = x → HasCuspPair G D (𝒯.old k) (𝒯.old k') →
      (∃ g : G, g ≠ 1 ∧ g • x = x ∧ g • 𝒯.old k = 𝒯.old k ∧ g • 𝒯.old k' = 𝒯.old k') ∨
        ∃ (hk : 𝒯.kv k = x) (hk' : 𝒯.kv k' = x) (a b : 𝒯.Child x), a ≠ b ∧
          ¬(𝒯.childGraph x).Adj a b ∧ (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k, hk⟩) a ∧
          (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k, hk⟩) b ∧
          (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k', hk'⟩) a ∧
          (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k', hk'⟩) b)
    {u v : F} (huv : HasCuspPair G D u v) (hu : u ∈ 𝒯.parentFaces x) (hv : v ∈ 𝒯.parentFaces x)
    {e : D.coxeterMatrix.Group} (he : D.coxeterRetraction {u, v} e = e) :
    𝒯.IsCuspidal hD x (inl e) := by
  obtain ⟨k, hk, rfl⟩ := hu
  obtain ⟨k', hk', rfl⟩ := hv
  have hgen : gen hD (𝒯.old k) * gen hD (𝒯.old k') = inl
      (D.coxeterMatrix.toCoxeterSystem.simple (𝒯.old k) *
        D.coxeterMatrix.toCoxeterSystem.simple (𝒯.old k')) := (map_mul _ _ _).symm
  have hc : 𝒯.IsCuspidal hD x (gen hD (𝒯.old k) * gen hD (𝒯.old k')) := by
    rcases hpair k k' hk hk' huv with ⟨g, hg, hgx, hgu, hgv⟩ | ⟨hk, hk', a, b, h⟩
    · refine 𝒯.isCuspidal_of_commute hD (q := incl hD g)
        (mul_mem (𝒯.gen_mem_vertexGroup hD ⟨k, hk, rfl⟩) (𝒯.gen_mem_vertexGroup hD ⟨k', hk', rfl⟩))
        (Subgroup.mem_sup_left ⟨g, hgx, rfl⟩) ?_ fun i j e => ?_
      · refine Commute.mul_left ?_ ?_ <;>
          · rw [commute_iff_eq, eq_comm, ← mul_inv_eq_iff_eq_mul, incl_mul_gen_mul_inv]
            simp only [hgu, hgv]
      · obtain rfl : j = 0 := eq_zero_of_zpow 𝒯.torsionFree hg (by
          have := congrArg (rightHom : Ext hD →* G) e
          rw [map_mul, map_zpow, map_zpow, map_one] at this
          simpa using this)
        rw [zpow_zero, mul_one] at e
        exact ⟨eq_zero_of_gen_mul_gen_zpow hD huv.1 huv.2.1 e, rfl⟩
    · exact 𝒯.isCuspidal_gen_mul_gen hD hk hk' (fun e => huv.1 (congrArg 𝒯.old e)) huv.2.1
        h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  obtain ⟨p, hp⟩ := SimpleGraph.exists_sq_eq_zpow_of_pair he
  refine 𝒯.isCuspidal_of_zpow hD ((𝒯.mem_vertexGroup_iff hD).2
    ⟨by simp, mem_setGroup_iff_coxeterRetraction.2 ?_⟩) two_ne_zero ?_
  · exact SimpleGraph.coxeterRetraction_eq_self_of_subset
      (by rintro z (rfl | rfl); exacts [⟨k, hk, rfl⟩, ⟨k', hk', rfl⟩]) he
  · rw [← map_zpow, zpow_two, hp, map_zpow, ← hgen]
    exact hc.zpow p

/-- Two nonadjacent faces have finitely many common neighbours. -/
theorem finite_common_neighbours {u v : F} (hS : IsSurfacePattern G D) (huv : u ≠ v)
    (hadj : ¬D.Adj u v) : (D.neighborSet u ∩ D.neighborSet v).Finite := by
  classical
  by_cases h : ∃ b d, b ≠ d ∧ ¬D.Adj b d ∧ b ∈ D.neighborSet u ∩ D.neighborSet v ∧
      d ∈ D.neighborSet u ∩ D.neighborSet v
  · obtain ⟨b, d, hbd, hbd', hb, hd⟩ := h
    refine (Set.toFinite {b, d}).subset fun w hw => hS.eq_or_eq_of_adj u b v d
      ⟨hb.1, hb.2.symm, hd.2, hd.1.symm, huv, hbd, hadj, hbd'⟩ w hw.1 hw.2
  · by_contra hinf
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    refine hS.cliqueFree (insert u T) ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (hT hb).1
      · exact (hT ha).1.symm
      · by_contra hnadj
        exact h ⟨a, b, hab, hnadj, hT ha, hT hb⟩
    · rw [Finset.card_insert_of_notMem fun hu => (hT hu).1.ne rfl, hcard]

/-- Without torsion, the combination of two independent commuting elements that has trivial image
is, up to conjugation, written in the two sides of a cusp. -/
theorem exists_conj_inr_or_exists_cuspPair (hS : IsSurfacePattern G D)
    (hfree : ∀ f : Multiplicative (ℤ × ℤ) →* G, Injective f → ∀ q (u : F), f q • u = u → q = 1)
    (hfix : ∀ g : G, g ≠ 1 → ∀ u v w : F, g • u = u → g • v = v → g • w = w →
      u = v ∨ u = w ∨ v = w)
    {f : Multiplicative (ℤ × ℤ) →* Ext hD} (hf : Injective f) :
    (∃ a : D.coxeterMatrix.Group, ∀ q, f q = inl a * inr (f q).right * (inl a)⁻¹) ∨
      ∃ (a e : D.coxeterMatrix.Group) (u v : F), inl a * inl e * (inl a)⁻¹ ∈ f.range ∧
        ¬IsOfFinOrder e ∧ HasCuspPair G D u v ∧ D.coxeterRetraction {u, v} e = e := by
  classical
  set g₁ := f (Multiplicative.ofAdd (1, 0))
  set g₂ := f (Multiplicative.ofAdd (0, 1))
  have hq : ∀ q, f q = g₁ ^ q.toAdd.1 * g₂ ^ q.toAdd.2 := fun q => by
    have e : q = Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ q.toAdd.1 *
        Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ q.toAdd.2 :=
      Multiplicative.toAdd.injective (by simp)
    conv_lhs => rw [e, map_mul, map_zpow, map_zpow]
  rcases SimpleGraph.exists_conj_inr_or_exists_commute_pair (hD := hD)
      (fun x y hxy hind i j v e => by
        obtain ⟨φ, hφ, hφxy⟩ := hxy.exists_monoidHom_zpow hind
        have h := hfree φ hφ _ v ((hφxy i j).symm ▸ e)
        rwa [ofAdd_eq_one, Prod.ext_iff] at h)
      ((Commute.all _ _).map f : Commute g₁ g₂) (fun i j e => by
        have := hf ((hq (Multiplicative.ofAdd (i, j))).trans (e.trans (map_one f).symm))
        simpa [Prod.ext_iff] using congrArg Multiplicative.toAdd this) with
    ⟨a, h₁, h₂⟩ | ⟨a, e, i, j, u, v, hn, he, huv, hadj, hkind⟩
  · refine Or.inl ⟨a, fun q => ?_⟩
    set ψ : Ext hD →* Ext hD :=
      (MulAut.conj (inl a : Ext hD)).toMonoidHom.comp (inr.comp rightHom)
    have e₁ : ψ g₁ = g₁ := h₁.symm
    have e₂ : ψ g₂ = g₂ := h₂.symm
    change f q = ψ (f q)
    rw [hq, map_mul, map_zpow, map_zpow, e₁, e₂]
  have hmem : inl a * inl e * (inl a)⁻¹ ∈ f.range :=
    hn ▸ mul_mem (zpow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩ : g₁ ∈ f.range) i)
      (zpow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩ : g₂ ∈ f.range) j)
  rcases hkind with ⟨y, hy, hye, hyu, hyv⟩ | ⟨heL, -, -⟩
  · have hfixe : autHom hD y e = e := by
      simpa using congrArg SemidirectProduct.left hye.eq
    obtain ⟨U, hU, g, hg⟩ := SimpleGraph.exists_finset_image_eq_of_isConj D hD
      (p := y) (a := e) (by rw [hfixe])
    have hsub : (U : Set F) ⊆ {u, v} := fun w hw => by
      obtain ⟨m, hm, hmw⟩ :=
        SimpleGraph.exists_pow_smul_eq_of_image_eq (MulAction.injective y) hU hw
      have hfixed : ∀ z : F, y • z = z → y ^ m • z = z := fun z hz => by
        have : y ∈ MulAction.stabilizer G z := hz
        exact pow_mem this m
      rcases hfix (y ^ m) (fun h => hy (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, h⟩)) u v w
        (hfixed u hyu) (hfixed v hyv) hmw with h | h | h
      exacts [absurd h huv, Or.inl h.symm, Or.inr h.symm]
    refine Or.inr ⟨a * g, g⁻¹ * e * g, u, v, ?_, fun h => he ?_,
      ⟨huv, hadj, Or.inl ⟨y, fun h => hy (h ▸ IsOfFinOrder.one), hyu, hyv⟩⟩,
      SimpleGraph.coxeterRetraction_eq_self_of_subset hsub hg⟩
    · convert hmem using 1
      simp only [map_mul, map_inv]
      group
    · have := (MulAut.conj g).toMonoidHom.isOfFinOrder h
      simpa [MulAut.conj_apply, mul_assoc] using this
  · obtain ⟨b, hb, d, hd, hbd, hbd'⟩ := SimpleGraph.exists_pair_of_not_isOfFinOrder heL he
    refine Or.inr ⟨a, e, b, d, hmem, he,
      ⟨hbd, hbd', Or.inr ⟨u, v, huv, hadj, hb.1.symm, hb.2.symm, hd.1.symm, hd.2.symm⟩⟩, ?_⟩
    exact SimpleGraph.coxeterRetraction_eq_self_of_subset (fun w hw => hS.eq_or_eq_of_adj u b v d
      ⟨hb.1, hb.2.symm, hd.2, hd.1.symm, huv, hbd, hadj, hbd'⟩ w hw.1 hw.2) heL

variable (𝒯)

/-- **Tori come from cusps of the children.** -/
theorem cuspidal_of_cusps (hS : IsSurfacePattern G D)
    (hfree : ∀ f : Multiplicative (ℤ × ℤ) →* G, Injective f → ∀ q (u : F), f q • u = u → q = 1)
    (hfix : ∀ g : G, g ≠ 1 → ∀ u v w : F, g • u = u → g • v = v → g • w = w →
      u = v ∨ u = w ∨ v = w)
    (hplane : ∀ f : Multiplicative (ℤ × ℤ) →* G, Injective f → ∀ (x : V) q, q ≠ 1 → f q • x = x →
      (∀ r, f r • x = x) ∨ 𝒯.FixesPair x (f q))
    (hannulus : ∀ (g : G) (x : V), g ≠ 1 → g • x = x → ∀ u v : F, u ≠ v → ¬D.Adj u v →
      g • u = u → g • v = v → 𝒯.FixesPair x g)
    (hpair : ∀ (x : V) k k', 𝒯.kv k = x → 𝒯.kv k' = x → HasCuspPair G D (𝒯.old k) (𝒯.old k') →
      (∃ g : G, g ≠ 1 ∧ g • x = x ∧ g • 𝒯.old k = 𝒯.old k ∧ g • 𝒯.old k' = 𝒯.old k') ∨
        ∃ (hk : 𝒯.kv k = x) (hk' : 𝒯.kv k' = x) (a b : 𝒯.Child x), a ≠ b ∧
          ¬(𝒯.childGraph x).Adj a b ∧ (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k, hk⟩) a ∧
          (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k, hk⟩) b ∧
          (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k', hk'⟩) a ∧
          (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k', hk'⟩) b)
    (f : Multiplicative (ℤ × ℤ) →* Ext hD) (hf : Injective f) (x : V) (h : Ext hD) (h1 : h ≠ 1)
    (hmem : h ∈ f.range) (hx : h ∈ 𝒯.vertexGroup hD x) : 𝒯.IsCuspidal hD x h := by
  classical
  obtain ⟨q, rfl⟩ := hmem
  set U := 𝒯.parentFaces x with hUdef
  set R := 𝒯.vertexRetract hD x
  have hγ : (f q).right • x = x := ((𝒯.mem_vertexGroup_iff hD).1 hx).1
  have hone : ∀ (a : D.coxeterMatrix.Group), (inl a : Ext hD).right • x = x := fun a => by simp
  have hRinl : ∀ a, R ⟨inl a, hone a⟩ = inl (D.coxeterRetraction U a) := fun a =>
    SemidirectProduct.ext rfl rfl
  have hRconj : ∀ (a : D.coxeterMatrix.Group) (z : Ext hD) (hz : z.right • x = x)
      (hz' : (inl a * z * (inl a)⁻¹).right • x = x),
      R ⟨inl a * z * (inl a)⁻¹, hz'⟩ =
        inl (D.coxeterRetraction U a) * R ⟨z, hz⟩ * (inl (D.coxeterRetraction U a))⁻¹ :=
    fun a z hz hz' => by
      rw [show (⟨inl a * z * (inl a)⁻¹, hz'⟩ : (MulAction.stabilizer G x).comap
          (rightHom : Ext hD →* G)) = ⟨inl a, hone a⟩ * ⟨z, hz⟩ * ⟨inl a, hone a⟩⁻¹ from rfl,
        map_mul, map_mul, map_inv, hRinl]
  have hconj : ∀ (a : D.coxeterMatrix.Group) z, 𝒯.IsCuspidal hD x z →
      𝒯.IsCuspidal hD x (inl (D.coxeterRetraction U a) * z *
        (inl (D.coxeterRetraction U a))⁻¹) := fun a z hz =>
    hz.conj (hRinl a ▸ 𝒯.vertexRetract_mem hD _)
  have hq : q ≠ 1 := fun e => h1 (by rw [e, map_one])
  have htors : ∀ p : ℤ, f q ^ p = 1 → p = 0 := fun p hp => by
    rw [← map_zpow] at hp
    by_contra hp0
    exact hq ((IsMulTorsionFree.zpow_eq_one_iff_left hp0).1 ((injective_iff_map_eq_one f).1 hf _ hp))
  rcases exists_conj_inr_or_exists_cuspPair hD hS hfree hfix hf with
    ⟨a, ha⟩ | ⟨a, e, u, v, ⟨p, hp⟩, he, huv, heuv⟩
  · set φ : Multiplicative (ℤ × ℤ) →* G := rightHom.comp f
    have hφ : Injective φ := (injective_iff_map_eq_one φ).2 fun r hr =>
      (injective_iff_map_eq_one f).1 hf r (by
        rw [ha r, show (f r).right = 1 from hr, map_one, mul_one, mul_inv_cancel])
    have hγx : (inr (φ q) : Ext hD).right • x = x := by simpa [φ] using hγ
    suffices 𝒯.IsCuspidal hD x (incl hD (φ q)) by
      have e : f q = inl (D.coxeterRetraction U a) * incl hD (φ q) *
          (inl (D.coxeterRetraction U a))⁻¹ := by
        have h₁ := 𝒯.vertexRetract_eq hD hx
        have h₂ := hRconj a (inr (φ q)) hγx (by simpa [φ] using hγ)
        rw [show R ⟨inr (φ q), hγx⟩ = incl hD (φ q) from
          SemidirectProduct.ext (map_one _) rfl] at h₂
        rw [← h₂]
        refine h₁.symm.trans (congrArg R (Subtype.ext ?_))
        exact ha q
      rw [e]
      exact hconj a _ this
    rcases hplane φ hφ x q hq hγ with hall | hp
    · obtain ⟨r, hr⟩ : ∃ r, ∀ i j : ℤ, q ^ i * r ^ j = 1 → i = 0 ∧ j = 0 := by
        by_cases hq₁ : q.toAdd.1 = 0
        · have hq₂ : q.toAdd.2 ≠ 0 := fun e => hq (Multiplicative.toAdd.injective
            (Prod.ext hq₁ e))
          refine ⟨Multiplicative.ofAdd (1, 0), fun i j e => ?_⟩
          have := congrArg Multiplicative.toAdd e
          simp [Prod.ext_iff, hq₁] at this
          exact ⟨this.2.resolve_right hq₂, this.1⟩
        · refine ⟨Multiplicative.ofAdd (0, 1), fun i j e => ?_⟩
          have := congrArg Multiplicative.toAdd e
          simp [Prod.ext_iff] at this
          obtain ⟨h₁, h₂⟩ := this
          obtain rfl : i = 0 := h₁.resolve_right hq₁
          exact ⟨rfl, by simpa using h₂⟩
      refine 𝒯.isCuspidal_of_commute hD (q := incl hD (φ r))
        (Subgroup.mem_sup_left ⟨_, hγ, rfl⟩) (Subgroup.mem_sup_left ⟨_, hall r, rfl⟩)
        (((Commute.all q r).map φ).map (incl hD)) fun i j e => hr i j (hφ (incl_injective hD ?_))
      simpa [map_mul, map_zpow] using e
    · exact isCuspidal_incl_of_fixesPair hD hγ (fun e => hq (hφ (e.trans (map_one φ).symm))) hp
  have hcomm : Commute (f q) (inl a * inl e * (inl a)⁻¹) := hp ▸ (Commute.all q p).map f
  have hn : (inl a * inl e * (inl a)⁻¹ : Ext hD).right • x = x := by simp
  by_cases hU : u ∈ U ∧ v ∈ U
  · set n' := R ⟨inl a * inl e * (inl a)⁻¹, hn⟩
    have hn' : n' = inl (D.coxeterRetraction U a) * inl e *
        (inl (D.coxeterRetraction U a))⁻¹ := by
      refine (hRconj a (inl e) (hone e) hn).trans ?_
      rw [hRinl,
        SimpleGraph.coxeterRetraction_eq_self_of_subset
          (by rintro z (rfl | rfl); exacts [hU.1, hU.2]) heuv]
    have hcusp : 𝒯.IsCuspidal hD x n' :=
      hn' ▸ hconj a _ (isCuspidal_inl_of_pair hD (hpair x) huv hU.1 hU.2 heuv)
    have hcomm' : Commute (f q) n' := by
      have : Commute (⟨f q, hγ⟩ : (MulAction.stabilizer G x).comap (rightHom : Ext hD →* G))
          ⟨_, hn⟩ := Subtype.ext hcomm.eq
      exact 𝒯.vertexRetract_eq hD hx ▸ this.map R
    by_cases hind : ∀ i j : ℤ, f q ^ i * n' ^ j = 1 → i = 0 ∧ j = 0
    · exact 𝒯.isCuspidal_of_commute hD hx (𝒯.vertexRetract_mem hD _) hcomm' hind
    obtain ⟨i, j, hij, hne⟩ : ∃ i j : ℤ, f q ^ i * n' ^ j = 1 ∧ ¬(i = 0 ∧ j = 0) := by
      by_contra hcon
      exact hind fun i j e => by_contra fun hne => hcon ⟨i, j, e, hne⟩
    have hi : i ≠ 0 := fun hi => by
      subst hi
      rw [zpow_zero, one_mul, hn', conj_zpow, conj_eq_one_iff, ← map_zpow,
        ← map_one (inl (φ := autHom hD)), inl_inj] at hij
      refine he (isOfFinOrder_iff_zpow_eq_one.2 ⟨j, fun hj => hne ⟨rfl, hj⟩, hij⟩)
    refine 𝒯.isCuspidal_of_zpow hD hx hi ?_
    rw [eq_inv_of_mul_eq_one_left hij, ← zpow_neg]
    exact hcusp.zpow _
  -- the element is conjugate to one over an element that fixes both sides
  set z := (inl a)⁻¹ * f q * inl a with hz
  have hze : Commute z (inl e) := by
    have := hcomm.map (MulAut.conj (inl a : Ext hD)⁻¹).toMonoidHom
    simpa [MulAut.conj_apply, hz, mul_assoc] using this
  have hswap : z.right * z.right ∈ MulAction.stabilizer G u ⊓ MulAction.stabilizer G v := by
    have h' := congrArg SemidirectProduct.left hze.eq
    simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply] at h'
    have hsupp := D.coxeterRetraction_image_autHom hD z.right heuv
    rw [show autHom hD z.right e = z.left⁻¹ * e * z.left by
      rw [mul_assoc, ← h', inv_mul_cancel_left]] at hsupp
    obtain ⟨hu, hv⟩ := SimpleGraph.pair_subset_of_conj heuv he hsupp
    rw [Set.image_pair] at hu hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩ <;> rw [MulAction.mem_stabilizer_iff, mul_smul]
    all_goals
      rcases hu with hu | hu <;> rcases hv with hv | hv
      all_goals first
        | exact absurd (hu.trans hv.symm) huv.1
        | simp only [← hu, ← hv]
  set w := z * z with hw
  set g := w.right with hg
  have hgu : g • u = u := (Subgroup.mem_inf.1 hswap).1
  have hgv : g • v = v := (Subgroup.mem_inf.1 hswap).2
  have hgx : g • x = x := by
    have : z.right = (f q).right := by simp [hz]
    change (z.right * z.right) • x = x
    rw [mul_smul, this, hγ, hγ]
  have hde : Commute w.left e := by
    have h' := congrArg SemidirectProduct.left (hze.mul_left hze).eq
    simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, ← hw] at h'
    rwa [← hg, SimpleGraph.autHom_eq_self_of_fixed (p := g) (by
      rintro y (rfl | rfl)
      exacts [hgu, hgv]) heuv] at h'
  have hd := SimpleGraph.coxeterRetraction_eq_self_of_commute heuv he hde
  have hfq : f q * f q = inl a * w * (inl a)⁻¹ := by
    rw [hw, hz]; group
  set y := R ⟨w, hgx⟩ with hy
  have hsq : f q * f q = inl (D.coxeterRetraction U a) * y *
      (inl (D.coxeterRetraction U a))⁻¹ := by
    rw [hy, ← hRconj a w hgx (by simpa using hgx), ← 𝒯.vertexRetract_eq hD (mul_mem hx hx)]
    exact congrArg R (Subtype.ext hfq)
  suffices 𝒯.IsCuspidal hD x y by
    refine 𝒯.isCuspidal_of_zpow hD hx two_ne_zero ?_
    rw [zpow_two, hsq]
    exact hconj a _ this
  set c := D.coxeterRetraction U w.left with hc
  have hyeq : y = inl c * inr g := SemidirectProduct.ext (by simp [hy, R, c, hUdef, vertexRetract_apply])
    (by simp [hy, R, g, vertexRetract_apply])
  have hymem : y ∈ 𝒯.vertexGroup hD x := 𝒯.vertexRetract_mem hD _
  have hL : (D.neighborSet u ∩ D.neighborSet v).Finite := finite_common_neighbours hS huv.1 huv.2.1
  by_cases hg1 : g = 1
  · have hcinf : ¬IsOfFinOrder c := fun hfin => by
      obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      have : (f q * f q) ^ k = 1 := by
        rw [hsq, conj_pow, hyeq, hg1, map_one, mul_one, ← map_pow, hk1, map_one, mul_one,
          mul_inv_cancel]
      have := htors (2 * k) (by rw [zpow_mul, zpow_two, zpow_natCast, this])
      omega
    set S := ({u, v} ∪ D.neighborSet u ∩ D.neighborSet v) ∩ U with hS'
    have hcS : D.coxeterRetraction S c = c := by
      conv_rhs => rw [hc, ← hd, SimpleGraph.coxeterRetraction_coxeterRetraction]
      rw [hc, SimpleGraph.coxeterRetraction_coxeterRetraction]
      conv_lhs => rw [← hd, SimpleGraph.coxeterRetraction_coxeterRetraction]
      congr 2
      rw [hS']
      ext
      simp only [Set.mem_inter_iff]
      tauto
    obtain ⟨b, hb, d, hdS, hbd, hbd'⟩ := SimpleGraph.exists_pair_of_not_isOfFinOrder hcS hcinf
    obtain ⟨hbL, hdL⟩ : b ∈ D.neighborSet u ∩ D.neighborSet v ∧
        d ∈ D.neighborSet u ∩ D.neighborSet v := by
      obtain ⟨(rfl | rfl) | hb', hbU⟩ := hb <;> obtain ⟨(rfl | rfl) | hd', hdU⟩ := hdS
      all_goals first
        | exact ⟨hb', hd'⟩
        | exact absurd rfl hbd
        | exact (hU ⟨hbU, hdU⟩).elim
        | exact (hU ⟨hdU, hbU⟩).elim
        | exact absurd hd'.1 hbd'
        | exact absurd hd'.2 hbd'
        | exact absurd hb'.1.symm hbd'
        | exact absurd hb'.2.symm hbd'
    have hcorner := hS.eq_or_eq_of_adj u b v d
      ⟨hbL.1, hbL.2.symm, hdL.2, hdL.1.symm, huv.1, hbd, huv.2.1, hbd'⟩
    have hcbd : D.coxeterRetraction ({b, d} ∪ {u, v} ∩ U) c = c :=
      SimpleGraph.coxeterRetraction_eq_self_of_subset (fun w hw => by
        rcases hw with ⟨hw | hw, hwU⟩
        · exact Or.inr ⟨hw, hwU⟩
        · exact Or.inl (hcorner w hw.1 hw.2)) hcS
    have hclique : D.IsClique (({u, v} : Set F) ∩ U) := by
      rintro p ⟨rfl | rfl, hp⟩ r ⟨rfl | rfl, hr⟩ hpr
      exacts [absurd rfl hpr, absurd ⟨hp, hr⟩ hU, absurd ⟨hr, hp⟩ hU, absurd rfl hpr]
    have hcc := SimpleGraph.mul_self_eq_of_subset_pair_union hclique
      (fun w hw => by rcases hw.1 with rfl | rfl; exacts [hbL.1, hbL.2])
      (fun w hw => by rcases hw.1 with rfl | rfl; exacts [hdL.1, hdL.2]) hcbd
    set c' := D.coxeterRetraction {b, d} c with hc'
    have hcusp := isCuspidal_inl_of_pair hD (hpair x) (u := b) (v := d) (e := c')
      ⟨hbd, hbd', Or.inr ⟨u, v, huv.1, huv.2.1, hbL.1.symm, hbL.2.symm, hdL.1.symm, hdL.2.symm⟩⟩
      hb.2 hdS.2 (by rw [hc', SimpleGraph.coxeterRetraction_coxeterRetraction, Set.inter_self])
    refine 𝒯.isCuspidal_of_zpow hD hymem two_ne_zero ?_
    rw [hyeq, hg1, map_one, mul_one, zpow_two, ← map_mul, hcc, map_mul, ← zpow_two]
    exact hcusp.zpow 2
  · have hempty : ∀ w, w ∉ D.neighborSet u ∩ D.neighborSet v := fun l hl => by
      have himg : hL.toFinset.image (g • ·) = hL.toFinset := by
        refine Finset.eq_of_subset_of_card_le (fun m hm => ?_) ?_
        · obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
          rw [Set.Finite.mem_toFinset] at hm' ⊢
          refine ⟨?_, ?_⟩
          · simpa [hgu] using hD g hm'.1
          · simpa [hgv] using hD g hm'.2
        · rw [Finset.card_image_of_injective _ (MulAction.injective g)]
      obtain ⟨m, hm, hml⟩ := SimpleGraph.exists_pow_smul_eq_of_image_eq (MulAction.injective g)
        himg (hL.mem_toFinset.2 hl)
      rcases hfix (g ^ m) (fun e => hg1 (𝒯.torsionFree g m hm.ne' e)) u v l
          (pow_mem (show g ∈ MulAction.stabilizer G u from hgu) m)
          (pow_mem (show g ∈ MulAction.stabilizer G v from hgv) m) hml with e | e | e
      exacts [huv.1 e, hl.1.ne e, hl.2.ne e]
    have hcS : D.coxeterRetraction ({u, v} ∩ U) c = c := by
      have hd' : D.coxeterRetraction {u, v} w.left = w.left :=
        SimpleGraph.coxeterRetraction_eq_self_of_subset
          (by rintro l (hl | hl); exacts [hl, absurd hl (hempty l)]) hd
      conv_lhs => rw [hc, ← hd', SimpleGraph.coxeterRetraction_coxeterRetraction]
      conv_rhs => rw [hc, ← hd', SimpleGraph.coxeterRetraction_coxeterRetraction]
      rw [SimpleGraph.coxeterRetraction_coxeterRetraction]
      congr 2
      ext
      simp only [Set.mem_inter_iff]
      tauto
    have hcc : c * c = 1 := SimpleGraph.mul_self_eq_one_of_isClique (by
      rintro p ⟨rfl | rfl, hp⟩ r ⟨rfl | rfl, hr⟩ hpr
      exacts [absurd rfl hpr, absurd ⟨hp, hr⟩ hU, absurd ⟨hr, hp⟩ hU, absurd rfl hpr]) hcS
    refine 𝒯.isCuspidal_of_zpow hD hymem two_ne_zero ?_
    have hy2 : y * y = incl hD (g * g) := by
      refine SemidirectProduct.ext ?_ (by simp [hyeq])
      simp only [hyeq, mul_left, mul_right, left_inl, right_inl, left_inr, map_one, one_mul,
        mul_one, incl, right_inr]
      rw [SimpleGraph.autHom_eq_self_of_fixed (p := g) (by
        rintro l ⟨rfl | rfl, -⟩
        exacts [hgu, hgv]) hcS, hcc]
    rw [zpow_two, hy2]
    refine isCuspidal_incl_of_fixesPair hD (by rw [mul_smul, hgx, hgx])
      (fun e => hg1 (𝒯.torsionFree g 2 two_ne_zero (by rw [pow_two, e]))) ?_
    exact hannulus _ x (fun e => hg1 (𝒯.torsionFree g 2 two_ne_zero (by rw [pow_two, e])))
      (by rw [mul_smul, hgx, hgx]) u v huv.1 huv.2.1 (by rw [mul_smul, hgu, hgu])
      (by rw [mul_smul, hgv, hgv])

end Manifold3.Pattern.TreeOfPieces

end
