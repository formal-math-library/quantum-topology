/-
The base presentations of a Seifert piece are the located presentations of the group of the base.
-/
import Canon.Lemmas.Links3.Proofs.GroupTheory.CyclicFactors
import Canon.Lemmas.Links3.Proofs.Seifert.StarTips
import Canon.Published3.Seifert.BasePresentation

/-!
# Presentations of the base group of a Seifert piece

Some proofs present the group of a Seifert piece modulo the fibre as a free product of a free group
and of finite cyclic groups, and also record where the factors come from: a half plane in the space
of fibres has the exceptional points in half discs along its edge, the free factor comes from what
lies over the rest, and a path along the edge past one half disc turns by a power of the generator
of its factor.  These records are exactly the official presentations of which this is true.

## Main definitions and results

* `Published3.Links.BasePresentation.exists_isBasePresentation`: a record is an official
  presentation.
* `Published3.Links.BasePresentation.Place` and `Place.Carries`: where the factors come from.
* `Published3.Links.BasePresentation.ofOfficial`: the record of an official presentation that comes
  from a place.
* `Published3.Links.BasePresentation.exists_eq_ofOfficial`: every record is the one of an official
  presentation.
-/

noncomputable section

namespace Published3.Links.BasePresentation

open Set Topology FundamentalGroup NormalSurfaces NormalSurfaces.SeifertBase Manifold3
open Monoid SeifertStar

variable {X : Type} [TopologicalSpace X] {S : SeifertFibration X} {x : X}

/-- **The base group of a Seifert piece.** Every base presentation `P` of the proofs is an official
presentation `φ` of the orbifold group of the base.  The orders of the cyclic factors are the
multiplicities of the exceptional fibres, taken in a suitable order, and `φ` sends the free part and
the generators `P.rotation i` of the cyclic factors to those of the free product. -/
theorem exists_isBasePresentation (hX : TorusUniqueness.IsToralPiece X)
    (P : Manifold3.BasePresentation S x) :
    ∃ (V : Fin P.r → S.FibredTube) (φ : FundamentalGroup X x →*
        Coprod (FreeGroup (Fin P.rank)) (CoprodI fun i => Multiplicative (ZMod (V i).α))),
      Seifert.IsBasePresentation V φ ∧ (∀ i, (V i).α = P.order i) ∧
      (∀ (g : FundamentalGroup X x) w, (g : _ ⧸ Subgroup.zpowers P.fibre) = P.free w →
        φ g = Coprod.inl w) ∧
      ∀ (g : FundamentalGroup X x) i, (g : _ ⧸ Subgroup.zpowers P.fibre) = P.rotation i →
        φ g = Coprod.inr (CoprodI.of (i := i) (.ofAdd 1)) := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have := S.t2Space_fibreSpace
  have := P.normal
  have hj := P.isOpenEmbedding
  have hE := P.exceptional_eq
  obtain ⟨C, hC, hcol, -⟩ := TorusUniqueness.exists_twoSidedCut hj hE
  -- fibred solid tori round the exceptional fibres
  have hD : ∀ k : Fin P.r, ∃ D : DiscChart S, D.disc ⟨0, by simp⟩ = P.j (cone k) ∧
      D.disc ⟨0, by simp⟩ ∈ interior (range D.disc) := fun k => by
    obtain ⟨D, hD⟩ := exists_discChart S (P.j (cone k))
    obtain ⟨v, hv⟩ := interior_subset hD
    rw [← hv] at hD
    have hv0 : (v : ℂ) = 0 := by
      by_contra h
      obtain ⟨e, he⟩ := D.exists_trivialization h hD
      exact (hE ▸ ⟨k, rfl⟩ : P.j (cone k) ∈ exceptional S) e (hv ▸ he)
    obtain rfl : v = ⟨0, by simp⟩ := Subtype.ext hv0
    exact ⟨D, hv, hD⟩
  choose D hDk hDi using hD
  have hcentre : ∀ k, S.fibreMk (tube (D k) (hDi k)).centre = P.j (cone k) := fun k =>
    (fibreMk_innerCore (D k) 1).trans (hDk k)
  have hα : ∀ k, 2 ≤ (D k).q := fun k => (mem_exceptional_iff hX (tube (D k) (hDi k))).1 (by
    rw [hcentre, hE]
    exact ⟨k, rfl⟩)
  -- their cores generate the cyclic factors
  obtain ⟨u, hu, hUP⟩ := exists_freeProduct_of_tips hj hX hC P.outer_mem hE hcol P.isOrbitClass
  choose y hy p hp using hu
  choose z hzc hzu hzgen hzα using fun k =>
    exists_core_generator hj hX hC hE P.isOrbitClass (hDi k) (hDk k) (hy k) (p k) (hp k)
  obtain ⟨n, f, hf, hgen, hfree⟩ := hUP z (fun k => (D k).q) hzu hzgen hzα
  obtain ⟨σ, hσ⟩ := CyclicFactors.exists_perm P.rotation_pow P.closure_eq P.exists_hom
    (c' := fun k => QuotientGroup.mk' (Subgroup.zpowers P.fibre) (z k)) (fun k => by
      rw [← map_pow, ← zpow_natCast]
      exact (QuotientGroup.eq_one_iff _).2 ((hzα k _).2 dvd_rfl)) hgen hfree
    (P.range_free.trans hf.symm) P.order_pos hα
  let V : Fin P.r → S.FibredTube := fun i => tube (D (σ i)) (hDi (σ i))
  have hV : ∀ i, (V i).α = P.order i := fun i => (hσ i).1
  -- the group modulo the fibre is the free product
  have hone : ∀ i, Multiplicative.ofAdd (1 : ZMod (V i).α) ^ P.order i = 1 := fun i => by
    rw [← hV, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  obtain ⟨Φ, hΦf, hΦr⟩ := P.exists_hom
    (Coprod (FreeGroup (Fin P.rank)) (CoprodI fun i => Multiplicative (ZMod (V i).α))) Coprod.inl
    (fun i => Coprod.inr (CoprodI.of (i := i) (.ofAdd 1))) fun i => by
      rw [← map_pow, ← map_pow, hone, map_one, map_one]
  have hΦ : Function.Bijective Φ := CyclicFactors.bijective_of_comp_eq
    (fun i => (hV i).symm ▸ P.rotation_pow i) P.closure_eq hΦf hΦr
  refine ⟨V, Φ.comp (QuotientGroup.mk' _), ⟨fun W hW => ?_,
    hΦ.2.comp (QuotientGroup.mk'_surjective _), ?_, fun i g hg => ?_⟩, hV,
    fun g w hg => (congrArg Φ hg).trans (DFunLike.congr_fun hΦf w),
    fun g i hg => (congrArg Φ hg).trans (hΦr i)⟩
  · obtain ⟨k, hk⟩ := hE.subset ((mem_exceptional_iff hX W).2 hW)
    refine ⟨σ.symm k, ?_⟩
    have h : S.fibres (V (σ.symm k)).centre W.centre := S.fibreMk_eq_iff.1 (by
      rw [← hk, Function.comp_apply, ← σ.apply_symm_apply k, σ.symm_apply_apply]
      exact hcentre _)
    rw [(V _).core_eq_fibre_centre, W.core_eq_fibre_centre]
    exact Set.ext fun y => ⟨S.fibres.trans (S.fibres.symm h), S.fibres.trans h⟩
  · refine le_antisymm (fun g hg => ?_) (Subgroup.normalClosure_le_normal fun g hg => ?_)
    · have h : P.fibre ∈ {g : FundamentalGroup X x | Seifert.IsRegularFibreClass S g} :=
        OrbitClass.isOrbitClass_iff.1 P.isOrbitClass
      exact Subgroup.zpowers_le.2 (Subgroup.subset_normalClosure h)
        ((QuotientGroup.eq_one_iff g).1 (hΦ.1 (hg.trans (map_one Φ).symm)))
    · refine (congrArg Φ ((QuotientGroup.eq_one_iff g).2 ?_)).trans (map_one Φ)
      rcases TorusUniqueness.eq_or_inv_of_isOrbitClass P.isOrbitClass
        (OrbitClass.isOrbitClass_iff.2 hg) with rfl | rfl
      exacts [Subgroup.mem_zpowers _, inv_mem (Subgroup.mem_zpowers _)]
  · obtain ⟨m, hm, hm'⟩ := (hσ i).2
    rw [← hV i] at hm
    obtain ⟨u, hu⟩ := hm
    refine ⟨u, ((Φ.comp (QuotientGroup.mk' _)).map_isConj (hg.isConj (hzc (σ i)))).trans ?_⟩
    have h := Φ.map_isConj hm'
    rwa [map_zpow, hΦr, ← map_zpow, ← map_zpow, ← ofAdd_zsmul, zsmul_one, ← hu] at h

/-- The classes of the regular fibres generate the powers of each of them. -/
theorem normalClosure_eq_zpowers [T2Space X] [LocallyPathConnectedSpace X]
    {h : FundamentalGroup X x} (hh : TorusFamily.IsOrbitClass S h) :
    Subgroup.normalClosure {g : FundamentalGroup X x | Seifert.IsRegularFibreClass S g} =
      Subgroup.zpowers h := by
  have := normal_zpowers_of_isOrbitClass hh
  refine le_antisymm (Subgroup.normalClosure_le_normal fun g hg => ?_)
    (Subgroup.zpowers_le.2 (Subgroup.subset_normalClosure (OrbitClass.isOrbitClass_iff.1 hh)))
  rcases TorusUniqueness.eq_or_inv_of_isOrbitClass hh (OrbitClass.isOrbitClass_iff.2 hg) with
    rfl | rfl
  exacts [Subgroup.mem_zpowers _, inv_mem (Subgroup.mem_zpowers _)]

variable (S x) in
/-- **The place of a base presentation**: a half plane in the space of fibres, with the exceptional
points at the centres of half discs along its edge and the base point over the region outside the
half discs, and the class of a regular fibre. -/
structure Place where
  /-- The number of half discs. -/
  r : ℕ
  /-- The half plane in the space of fibres. -/
  j : HalfPlane → Quotient S.fibres
  isOpenEmbedding : IsOpenEmbedding j
  exceptional_eq : exceptional S = range (j ∘ cone (r := r))
  mem_baseInterior_iff : ∀ z : HalfPlane, j z ∈ baseInterior S ↔ 0 < (z : ℂ).im
  outer_mem : S.fibreMk x ∈ (j '' {z | ∃ k : Fin r, radius k z ≤ 3 / 8})ᶜ
  /-- The class of the fibre. -/
  fibre : FundamentalGroup X x
  isOrbitClass : TorusFamily.IsOrbitClass S fibre

/-- The free product that a homomorphism at a place goes to. -/
abbrev Factors {r : ℕ} (k : ℕ) (α : Fin r → ℕ) : Type :=
  Coprod (FreeGroup (Fin k)) (CoprodI fun i => Multiplicative (ZMod (α i)))

/-- The free factor and the generators of the cyclic factors generate the free product. -/
theorem closure_factors {r k : ℕ} (α : Fin r → ℕ) :
    Subgroup.closure (range (Coprod.inl : FreeGroup (Fin k) →* Factors k α) ∪
      range fun i => (Coprod.inr (CoprodI.of (i := i) (.ofAdd 1)) : Factors k α)) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun y => ?_
  induction y using Coprod.induction_on with
  | inl w => exact Subgroup.subset_closure (.inl ⟨w, rfl⟩)
  | inr z =>
    induction z using CoprodI.induction_on with
    | one => exact map_one (Coprod.inr : _ →* Factors k α) ▸ one_mem _
    | of i a =>
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective a.toAdd
      have h : a = .ofAdd 1 ^ m := by
        rw [← ofAdd_toAdd a, ← hm, ← ofAdd_zsmul, zsmul_one]
      rw [h, map_zpow, map_zpow]
      exact zpow_mem (Subgroup.subset_closure (.inr ⟨i, rfl⟩)) m
    | mul x y hx hy => exact map_mul (Coprod.inr : _ →* Factors k α) x y ▸ mul_mem hx hy
  | mul x y hx hy => exact mul_mem hx hy

/-- The homomorphism `φ` **comes from the place** `Q`: it carries the group of the region outside
the half discs onto the free factor, and a path that runs along the edge past one half disc goes to
a power of the generator of its cyclic factor, up to the free factor on both sides. -/
structure Place.Carries (Q : Place S x) {k : ℕ} {α : Fin Q.r → ℕ}
    (φ : FundamentalGroup X x →* Factors k α) : Prop where
  map_outer : (Canon.CharacterVariety.pi1Image
    (S.fibreMk ⁻¹' (Q.j '' {z | ∃ k : Fin Q.r, radius k z ≤ 3 / 8})ᶜ) ⟨x, Q.outer_mem⟩
      (Path.refl x)).map φ = MonoidHom.range (N := Factors k α) Coprod.inl
  exists_eq_of_edge : ∀ (i : Fin Q.r) (y y' : X) (p : Path x y) (l : Path y y') (p' : Path x y'),
    (∀ t, S.fibreMk (p t) ∈ (Q.j '' {z | ∃ k : Fin Q.r, radius k z ≤ 3 / 8})ᶜ) →
    (∀ t, S.fibreMk (p' t) ∈ (Q.j '' {z | ∃ k : Fin Q.r, radius k z ≤ 3 / 8})ᶜ) →
    (∀ (t : unitInterval) (z : HalfPlane),
      (z : ℂ) = (((i : ℕ) : ℝ) - 1 / 2 + t : ℝ) → S.fibreMk (l t) = Q.j z) →
    ∃ (a b : FreeGroup (Fin k)) (e : ℤ),
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans l).trans p'.symm))) =
        Coprod.inl a * Coprod.inr (CoprodI.of (i := i) (.ofAdd 1)) ^ e * Coprod.inl b

section OfOfficial

variable (hX : TorusUniqueness.IsToralPiece X) (Q : Place S x) {k : ℕ} {V : Fin Q.r → S.FibredTube}
  {φ : FundamentalGroup X x →* Factors k fun i => (V i).α} (hφ : Seifert.IsBasePresentation V φ)

include hX hφ in
/-- The kernel of an official presentation. -/
theorem ker_eq_zpowers : φ.ker = Subgroup.zpowers Q.fibre := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  exact hφ.ker_eq.trans (normalClosure_eq_zpowers Q.isOrbitClass)

include hX in
/-- The powers of the fibre are a normal subgroup. -/
theorem normal_zpowers_fibre : (Subgroup.zpowers Q.fibre).Normal :=
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  normal_zpowers_of_isOrbitClass Q.isOrbitClass

section Quotient

variable [(Subgroup.zpowers Q.fibre).Normal]

/-- An official presentation as a homomorphism of the group modulo the fibre. -/
def quotientHom : FundamentalGroup X x ⧸ Subgroup.zpowers Q.fibre →* Factors k fun i => (V i).α :=
  QuotientGroup.lift (Subgroup.zpowers Q.fibre) φ (ker_eq_zpowers hX Q hφ).ge

/-- It is bijective. -/
theorem bijective_quotientHom : Function.Bijective (quotientHom hX Q hφ) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun q hq => ?_, fun y => ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff g).2 ((ker_eq_zpowers hX Q hφ).le hq)
  · obtain ⟨g, rfl⟩ := hφ.surjective y
    exact ⟨g, rfl⟩

/-- An official presentation as an isomorphism of the group modulo the fibre. -/
def quotientEquiv : FundamentalGroup X x ⧸ Subgroup.zpowers Q.fibre ≃* Factors k fun i => (V i).α :=
  MulEquiv.ofBijective (quotientHom hX Q hφ) (bijective_quotientHom hX Q hφ)

end Quotient

/-- **The record of an official presentation** that comes from a place. -/
def ofOfficial (hQ : Q.Carries φ) : Manifold3.BasePresentation S x :=
  letI := normal_zpowers_fibre hX Q
  let e := quotientEquiv hX Q hφ
  { r := Q.r
    j := Q.j
    isOpenEmbedding := Q.isOpenEmbedding
    exceptional_eq := Q.exceptional_eq
    mem_baseInterior_iff := Q.mem_baseInterior_iff
    outer_mem := Q.outer_mem
    fibre := Q.fibre
    isOrbitClass := Q.isOrbitClass
    normal := normal_zpowers_fibre hX Q
    not_isOfFinOrder := TorusUniqueness.not_isOfFinOrder_of_isOrbitClass hX Q.isOrbitClass
    rank := k
    free := e.symm.toMonoidHom.comp Coprod.inl
    injective_free := e.symm.injective.comp Coprod.inl_injective
    range_free := by
      ext q
      have h : q ∈ (e.symm.toMonoidHom.comp Coprod.inl).range ↔
          e q ∈ MonoidHom.range (N := Factors k fun i => (V i).α) Coprod.inl :=
        exists_congr fun w => e.symm_apply_eq
      rw [h, ← hQ.map_outer]
      exact ⟨fun ⟨g, hg, hgq⟩ => ⟨g, hg, e.injective hgq⟩, fun ⟨g, hg, hgq⟩ => ⟨g, hg, hgq ▸ rfl⟩⟩
    rotation := fun i => e.symm (Coprod.inr (CoprodI.of (i := i) (.ofAdd 1)))
    order := fun i => (V i).α
    order_pos := fun i => (V i).α_pos
    rotation_pow := fun i => by
      rw [← map_pow, ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self,
        zero_mul, ofAdd_zero, map_one, map_one, map_one]
    closure_eq := by
      have h := congrArg (Subgroup.map e.symm.toMonoidHom)
        (closure_factors (k := k) fun i => (V i).α)
      rwa [MonoidHom.map_closure, image_union, ← range_comp, ← range_comp,
        Subgroup.map_top_of_surjective _ e.symm.surjective] at h
    exists_hom := fun G _ f C hC =>
      ⟨(Coprod.lift f (CoprodI.lift fun i => CyclicFactors.ofPowEqOne (C i) (hC i))).comp
        e.toMonoidHom, MonoidHom.ext fun w => by simp, fun i => by
          simp [CyclicFactors.ofPowEqOne_one]⟩
    exists_eq_of_edge := fun i y y' p l p' hp hp' hl => by
      obtain ⟨a, b, m, h⟩ := hQ.exists_eq_of_edge i y y' p l p' hp hp' hl
      refine ⟨a, b, m, e.injective (h.trans ?_)⟩
      simp }

end OfOfficial

/-- The place of a record. -/
abbrev place (P : Manifold3.BasePresentation S x) : Place S x :=
  ⟨P.r, P.j, P.isOpenEmbedding, P.exceptional_eq, P.mem_baseInterior_iff, P.outer_mem, P.fibre,
    P.isOrbitClass⟩

/-- **Every record is the one of an official presentation** that comes from its place. -/
theorem exists_eq_ofOfficial (hX : TorusUniqueness.IsToralPiece X)
    (P : Manifold3.BasePresentation S x) :
    ∃ (V : Fin P.r → S.FibredTube) (φ : FundamentalGroup X x →* Factors P.rank fun i => (V i).α)
      (hφ : Seifert.IsBasePresentation V φ) (hQ : (place P).Carries φ),
      P = ofOfficial hX (place P) hφ hQ := by
  obtain ⟨V, φ, hφ, hα, hfree, hrot⟩ := exists_isBasePresentation hX P
  have hn : (Subgroup.zpowers (place P).fibre).Normal := P.normal
  have hn' : (Subgroup.zpowers P.fibre).Normal := P.normal
  let e := quotientEquiv hX (place P) hφ
  have h1 (w : FreeGroup (Fin P.rank)) : e (P.free w) = Coprod.inl w := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (P.free w)
    rw [← hg]
    exact hfree g w hg
  have h2 (i : Fin P.r) : e (P.rotation i) = Coprod.inr (CoprodI.of (i := i) (.ofAdd 1)) := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (P.rotation i)
    rw [← hg]
    exact hrot g i hg
  have hQ : (place P).Carries φ := by
    refine ⟨Subgroup.ext fun y => ⟨?_, ?_⟩, fun i y y' p l p' hp hp' hl => ?_⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨w, hw⟩ := P.range_free.ge ⟨g, hg, rfl⟩
      exact ⟨w, (hfree g w hw.symm).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨g, hg, hgw⟩ := P.range_free.le ⟨w, rfl⟩
      exact ⟨g, hg, hfree g w hgw⟩
    · obtain ⟨a, b, m, h⟩ := P.exists_eq_of_edge i y y' p l p' hp hp' hl
      refine ⟨a, b, m, (congrArg e h).trans ?_⟩
      rw [map_mul, map_mul, map_zpow, h1, h1, h2]
  refine ⟨V, φ, hφ, hQ, ?_⟩
  have h3 : P.free = e.symm.toMonoidHom.comp Coprod.inl :=
    MonoidHom.ext fun w => (e.symm_apply_eq.2 (h1 w).symm).symm
  have h4 : P.rotation = fun i => e.symm (Coprod.inr (CoprodI.of (i := i) (.ofAdd 1))) :=
    funext fun i => (e.symm_apply_eq.2 (h2 i).symm).symm
  have h5 : P.order = fun i => (V i).α := funext fun i => (hα i).symm
  cases P
  exact (Manifold3.BasePresentation.mk.injEq ..).mpr
    ⟨rfl, rfl, rfl, rfl, heq_of_eq h3, heq_of_eq h4, heq_of_eq h5⟩

end Published3.Links.BasePresentation

end
