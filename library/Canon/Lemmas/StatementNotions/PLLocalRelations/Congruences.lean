import Canon.Lemmas.StatementNotions.PLFields.Homeomorphisms
import Canon.Lemmas.StatementNotions.PLSkeinModule.Boundary

/-!
# Local relations from equivalence relations

An equivalence relation on fields that is compatible with gluing gives a local relation: the
combinations of fields that vanish on equivalence classes.  Then fields whose difference is a
boundary in the blob complex are equivalent.

## Main definitions

* `PLBlob.SystemOfFields.Congruence S`: the equivalence relations that are compatible with gluing.
* `PLBlob.SystemOfFields.Congruence.relations r K`: the local relation.

## Main results

* `PLBlob.SystemOfFields.Congruence.of_sub_mem_range`: homologous fields are equivalent.
-/

open CategoryTheory Function Set

universe w

noncomputable section

/-- A combination that vanishes on the classes of a map `p` vanishes on those of a coarser one. -/
theorem Finsupp.mapDomain_eq_zero_of_forall {α β γ K : Type*} [AddCommMonoid K] {p : α → β}
    {q : α → γ} {u : α →₀ K} (hu : u.mapDomain p = 0)
    (h : ∀ x ∈ u.support, ∀ y ∈ u.support, p x = p y → q x = q y) : u.mapDomain q = 0 := by
  rcases u.support.eq_empty_or_nonempty with h0 | ⟨x₀, -⟩
  · rw [Finsupp.support_eq_empty.1 h0, Finsupp.mapDomain_zero]
  · have h1 : FactorsThrough (fun x : u.support ↦ q x) fun x : u.support ↦ p x :=
      fun x y ↦ h x x.2 y y.2
    rw [Finsupp.mapDomain_congr (g := extend (fun x : u.support ↦ p x) (fun x ↦ q x)
        (fun _ ↦ q x₀) ∘ p) fun x hx ↦ (h1.extend_apply _ ⟨x, hx⟩).symm, Finsupp.mapDomain_comp, hu,
      Finsupp.mapDomain_zero]

namespace PLBlob.SystemOfFields

variable {n : ℕ}

/-- An equivalence relation on the fields on all manifolds is a **congruence** if equivalent fields
have the same boundary value, extended isotopic fields on a ball are equivalent, and homeomorphisms
and gluing preserve equivalence. -/
structure Congruence (S : SystemOfFields (n + 1)) where
  /-- Equivalence of fields. -/
  setoid (M : Manifold (n + 1)) : Setoid (S.Field M)
  bd_eq {M : Manifold (n + 1)} {x y : S.Field M} : setoid M x y → S.bd x = S.bd y
  of_extendedIsotopic {B : Manifold (n + 1)} {x y : S.Field B} :
    B.IsBall → ExtendedIsotopic S x y → setoid B x y
  map {M M' : Manifold (n + 1)} (e : M.Homeo M') {x y : S.Field M} :
    setoid M x y → setoid M' (S.map e x) (S.map e y)
  glue {P R Z M : Manifold (n + 1)} {i : P → Z} {j : R → Z} (h : GluingSequence Z M)
    {x y : S.Field M} {x' y' : S.Field P} {z : S.Field R} : Manifold.IsSum i j →
      S.Restricts (h.proj ∘ i) x x' → S.Restricts (h.proj ∘ i) y y' →
        S.Restricts (h.proj ∘ j) x z → S.Restricts (h.proj ∘ j) y z → setoid P x' y' → setoid M x y

namespace Congruence

variable {S : SystemOfFields (n + 1)} (r : Congruence S) (K : Type w) [CommRing K]

/-- The combinations of fields with boundary value `b` that vanish on equivalence classes. -/
def rel (B : Manifold (n + 1)) (b : S.Field B.boundary) : Submodule K (S.Field B →₀ K) :=
  Finsupp.supported K K {x | S.bd x = b} ⊓
    LinearMap.ker (Finsupp.lmapDomain K K (Quotient.mk (r.setoid B)))

variable {r K}

theorem mapDomain_mem_rel {B B' : Manifold (n + 1)} {b b'} {u : S.Field B →₀ K}
    (hu : u ∈ r.rel K B b) (F : S.Field B → S.Field B') (hb : ∀ x ∈ u.support, S.bd (F x) = b')
    (hF : ∀ x ∈ u.support, ∀ y ∈ u.support, r.setoid B x y → r.setoid B' (F x) (F y)) :
    u.mapDomain F ∈ r.rel K B' b' := by
  classical
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    exact hb y hy
  · change (u.mapDomain F).mapDomain _ = 0
    rw [← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_eq_zero_of_forall hu.2 fun x hx y hy h ↦
      Quotient.sound (hF x hx y hy (Quotient.exact h))

variable (r K)

/-- The **local relation of a congruence**: the combinations of fields with given boundary value
that vanish on equivalence classes. -/
def relations : LocalRelations S K where
  rel B _ b := r.rel K B b
  bd_eq_of_mem hu x hx := hu.1 hx
  map_rel _ _ := map_lmapDomain_eq (rel := r.rel K) fun e _ _ hu ↦ mapDomain_mem_rel hu _
    (fun x hx ↦ by rw [bd_map, hu.1 hx]) fun x _ y _ ↦ r.map e
  sub_mem_of_extendedIsotopic hB x y h := by
    refine ⟨sub_mem (Finsupp.single_mem_supported K _ h.1.1)
      (Finsupp.single_mem_supported K _ h.1.2), ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Quotient.sound (r.of_extendedIsotopic hB h.2), sub_self]
  ideal _ _ h _ glued _ _ _ hij hu hr := mapDomain_mem_rel hu glued (fun x hx ↦ (hr x hx).2.2)
    fun x hx y hy ↦ r.glue h hij (hr x hx).1 (hr y hy).1 (hr x hx).2.1 (hr y hy).2.1

variable {r K}

/-- **Homologous fields are equivalent**: if the difference of two fields is a boundary in the blob
complex, then they are equivalent. -/
theorem of_sub_mem_range [Nontrivial K] {X : Manifold (n + 1)} {c : S.Field X.boundary}
    {x y : {x : S.Field X // S.bd x = c}} (h : (r.relations K).fieldChains c
      (Finsupp.single x 1 - Finsupp.single y 1) ∈
        LinearMap.range (((r.relations K).blobComplex {c}).d 1 0).hom) : r.setoid X x.1 y.1 := by
  let q (x : {x : S.Field X // S.bd x = c}) : Quotient (r.setoid X) := Quotient.mk _ x.1
  let ψ : ((r.relations K).blobComplex {c}).X 0 →ₗ[K] Quotient (r.setoid X) →₀ K :=
    Finsupp.lmapDomain K K q ∘ₗ
      (LinearEquiv.ofBijective _ ((r.relations K).fieldChains_bijective c)).symm.toLinearMap
  have hψ (u) : ψ ((r.relations K).fieldChains c u) = Finsupp.lmapDomain K K q u :=
    congrArg (Finsupp.mapDomain q) ((LinearEquiv.ofBijective _ _).symm_apply_apply u)
  have hd : ψ ∘ₗ (((r.relations K).blobComplex {c}).d 1 0).hom = 0 := by
    refine LocalRelations.chains_hom_ext fun B x v hx ↦ ?_
    obtain ⟨⟨hcut, hxc : S.bd x = c⟩, hv⟩ := id hx
    refine (congrArg ψ (LocalRelations.d_chain (x := ⟨x, hxc⟩) hx)).trans ((hψ _).trans ?_)
    have hB : Minimal (· ∈ SignedTuples.entries B) (B 0) := ⟨by simp, fun b hb _ ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
      rw [Subsingleton.elim i 0]⟩
    have hv0 : v (B 0) ∈ r.rel K _ (S.bd (S.restrict (B 0) x)) := hv (B 0) hB
    rw [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    refine Finsupp.mapDomain_eq_zero_of_forall hv0.2 fun e he e' he' hee ↦ Quotient.sound ?_
    obtain ⟨R, M, i, j, h, m, m', s, hij, hi, -, hm, hm', -, hs, hs', hie⟩ :=
      (hcut.replace hB e).exists_replace hB e'
    have he1 := (hcut.replace hB e).restricts hB.1
    rw [hcut.restrict_replace_self hB (hv0.1 he).symm] at he1
    rw [hcut.replace_replace hB (hv0.1 he').symm] at hm'
    exact r.glue h hij (hi.symm ▸ he1) (S.restricts_comp hm'.restricts_proj
      (hie ((hcut.bd_restrict_replace hB hB.1 e).trans (hv0.1 he').symm)))
        (S.restricts_comp hm.restricts_proj hs) (S.restricts_comp hm'.restricts_proj hs')
          (Quotient.exact hee)
  obtain ⟨z, hz⟩ := h
  have h1 := LinearMap.congr_fun hd z
  rw [LinearMap.comp_apply, hz, hψ, LinearMap.zero_apply, map_sub, Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single, sub_eq_zero] at h1
  exact Quotient.exact (Finsupp.single_left_injective one_ne_zero h1)

end Congruence

end PLBlob.SystemOfFields

end
