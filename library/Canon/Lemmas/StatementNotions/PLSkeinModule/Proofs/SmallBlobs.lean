import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.BlobBoxes
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.LensMaps
import Canon.Lemmas.StatementNotions.PLSkeinModule.Boundary

/-!
# Boundaries are local relations

Parts of the boundary of a blob may be glued together, but over a field each chain of the blob
complex can be moved to small blobs, and these lie in embedded balls.

## Main results

* `PLBlob.LocalRelations.replace_mem_relations_of_small`: local relations on a small blob.
* `PLBlob.LocalRelations.d_toSkeinModule`: boundaries vanish in the skein module.
-/

open Set Function PLTopology PLBlob CategoryTheory FurtherProofs.BlobGluing

universe w

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)}

section

variable {K : Type w} [CommRing K] (U : LocalRelations S K) {c : S.Field X.boundary}

/-- Local relations on a small blob. -/
theorem replace_mem_relations_of_small {z : X} (C : BoxChart X z) {t : ℝ} (ht : t < C.size)
    {q : Blob X} (hq : ∀ y, C.radius (q.map y) < t) {x : {x : S.Field X // S.bd x = c}}
    (hx : S.IsCut {q} x.1) {v : S.Field q.ball →₀ K} (hv : v ∈ U.relOn q x.1) :
    v.mapDomain (replaceOn q x) ∈ U.relations c := by
  classical
  obtain ⟨M, s, m, hm, hQ⟩ := id hx
  obtain ⟨T₀, hT₀, h₀⟩ := exists_finite_isCover_level X C.isPL_radius
  obtain ⟨T₁, hT₁, h₁⟩ := exists_isMeagre_isCut_of_hasPart S hm hQ s.hasPart_id C.isPL_radius
  obtain ⟨T₂, hT₂, h₂⟩ := exists_isMeagre_restricts C.isPL_radius x.1
  -- a box around the blob, of a generic size
  obtain ⟨y₀, -⟩ := q.exists_notMem_rim
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMaxOn ⟨y₀, mem_univ _⟩
    (C.continuous_radius.comp q.isPart_map.isPL.continuous).continuousOn
  obtain ⟨r, ⟨hr₁, hr₂⟩, hr⟩ := ((hT₀.isMeagre.union hT₁).union hT₂).exists_mem_Ioo (hq y₁)
  have h0 : 0 < r := (C.radius_nonneg _).trans_lt hr₁
  obtain ⟨D, i, hi, hip, rfl : i = D.map⟩ := C.exists_isBlob (isPart_id X) h0 (hr₂.trans ht)
  have hqD : q ≤ D := C.le_of_forall_radius_lt (isPart_id X) (hr₂.trans ht) ⟨D.map, hi, hip, rfl⟩
    q.isPart_map rfl fun y => (hy₁ (mem_univ y)).trans_lt hr₁
  have hcut : S.IsCut {q, D} x.1 := by
    refine h₁ r (fun h => hr (.inl (.inr h))) D D.map hi rfl _ fun b hb => ?_
    obtain rfl | hb := Finset.mem_insert.1 hb
    · refine .inr ⟨Finset.mem_singleton_self b, .inr fun s' _ hs' => .inl fun y => ?_⟩
      obtain rfl : s' = b.map := hs'
      exact (hy₁ (mem_univ y)).trans hr₁.le
    · exact .inl (Finset.mem_singleton.1 hb)
  obtain ⟨E, R, N, a, b, p, p', hab, ha, hb⟩ := h₀ r fun h => hr (.inl (.inl h))
  obtain ⟨e, he⟩ := IsPiece.exists_homeo ⟨hab.isPL_left, hab.injective_left, ha⟩ hi
  obtain ⟨f, hf⟩ := h₂ r (fun h => hr (.inr h)) R b (.inr ⟨hab.isPL_right, hab.injective_right, hb⟩)
  have hq : Minimal (· ∈ ({q, D} : Finset (Blob X))) q := ⟨by simp, fun b hb _ => by
    obtain rfl | hb := Finset.mem_insert.1 hb
    exacts [le_rfl, Finset.mem_singleton.1 hb ▸ hqD]⟩
  have key := U.replace_mem_relations (he ▸ hab.comp_homeo e)
    (hcut.mono (Finset.subset_insert q {D})) hf (U.mapDomain_mem_relOn hcut hq (by simp) hqD hv)
  rwa [← Finsupp.mapDomain_comp, show replaceOn D x ∘ _ = replaceOn q x from funext fun y =>
    Subtype.ext (hcut.replace_restrict hq (by simp) hqD y)] at key

/-- Small blobs lie in boxes. -/
theorem exists_forall_box (X : Manifold (n + 1)) : ∃ δ > 0, ∀ q : Blob X,
    (∀ y y', dist (q.map y) (q.map y') < δ) → ∃ (z : X) (C : BoxChart X z), ∃ t < C.size,
      ∀ y, C.radius (q.map y) < t := by
  let C (z : X) : BoxChart X z := (nonempty_boxChart X z).some
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X))
    (fun z => isOpen_lt (C z).continuous_radius (continuous_const (y := (C z).size / 2)))
    fun z _ => mem_iUnion.2 ⟨z, (C z).radius_self.trans_lt (half_pos (C z).size_pos)⟩
  refine ⟨δ, hδ, fun q hq => ?_⟩
  obtain ⟨y₀, -⟩ := q.exists_notMem_rim
  obtain ⟨z, hz⟩ := h (q.map y₀) (mem_univ _)
  exact ⟨z, C z, _, half_lt_self (C z).size_pos, fun y => hz (hq y y₀)⟩

end

variable {K : Type w} [Field K] (U : LocalRelations S K) (c : S.Field X.boundary)

/-- **Boundaries vanish in the skein module.** -/
theorem d_toSkeinModule : (U.blobComplex {c}).d 1 0 ≫ U.toSkeinModule c = 0 := by
  classical
  let ν := names X
  let φ := ((U.blobComplex {c}).d 1 0 ≫ U.toSkeinModule c).hom
  obtain ⟨δ, hδ, hbox⟩ := exists_forall_box X
  -- extend the map to all chains on sets of blobs
  have hker : LinearMap.ker (chainsToSets U {c} ν 1) = ⊥ :=
    LinearMap.ker_eq_bot_of_injective (chainsToSets_injective U {c} ν 1)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (K := K)
    (V := (U.blobComplex {c}).X 1) (V' := Finset (Names X) →₀ S.Field X →₀ K)
    (chainsToSets U {c} ν 1) hker
  -- small blobs
  have hsmall (B : Finset (Names X)) (hB : B.card = 1) (hBδ : (B : Set (Names X)) ⊆ smallBlobs ν δ)
      (v) (hv : v ∈ (blobCuts U ν).labels {x | S.bd x ∈ ({c} : Set _)} B) :
      φ (g (Finsupp.single B v)) = 0 := by
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hB
    let A : Fin 1 ↪ Blob X := ⟨fun _ => ν q, injective_of_subsingleton _⟩
    have hA : entries A = {ν q} := Finset.map_singleton A 0
    have hA' : entries A = Finset.map ν.toEmbedding {q} := hA
    have hA'' : Finset.map ν.symm.toEmbedding (entries A) = {q} := by simp [hA]
    have hmin : Minimal (· ∈ entries A) (ν q) := hA.symm ▸ minimal_singleton (ν q)
    rw [← labels_map_names, ← range_toFields] at hv
    obtain ⟨t, rfl⟩ := hv
    have ht : φ (gen (U.labels {c}) A hA'.subset t) = 0 := by
      refine LinearMap.congr_fun (g := 0)
        (f := (φ ∘ₗ gen (U.labels {c}) A hA'.subset : U.Labels {c} _ →ₗ[K] _))
        (labels_hom_ext fun x v hx => ?_) t
      obtain ⟨z, C, s, hs, hq⟩ := hbox (ν q) (hBδ (Finset.mem_singleton_self q))
      have hx' : U.IsDiagram {c} (entries A) x v := hA' ▸ hx
      refine (congrArg φ (gen_diagram hA')).trans ((congrArg (U.toSkeinModule c)
        (d_chain (x := ⟨x, hx.1.2⟩) hx')).trans ((toSkeinModule_fieldChains ..).trans
          ((Submodule.Quotient.mk_eq_zero _).2 (U.replace_mem_relations_of_small C hs hq
            (hx'.1.1.mono hA.superset) (hx'.2 (ν q) hmin)))))
    obtain ⟨ε, hε⟩ := exists_toSets_gen ν.symm (V := U.labels {c}) (ι := toFields U {c})
      toFields_res A
    have h1 : chainsToSets U {c} ν 1 (gen (U.labels {c}) A hA'.subset t) =
        (ε : ℤ) • Finsupp.single {q} (toFields U {c} _ t) :=
      (hε hA'.subset t).trans (congrArg (fun B => (ε : ℤ) • Finsupp.single B _) hA'')
    have h2 : Finsupp.single {q} (toFields U {c} _ t) =
        (ε : ℤ) • chainsToSets U {c} ν 1 (gen (U.labels {c}) A hA'.subset t) := by
      rw [h1, smul_smul, Int.units_coe_mul_self, one_smul]
    rw [h2]
    exact (map_zsmul (φ ∘ₗ g) _ _).trans ((congrArg _ ((congrArg φ (LinearMap.congr_fun hg _)).trans
      ht)).trans (smul_zero _))
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hz : chainsToSets U {c} ν 1 x ∈ chainsOn {B | B.card = 1}
      ((blobCuts U ν).labels {x | S.bd x ∈ ({c} : Set _)}) :=
    range_chainsToSets (U := U) (C := {c}) ν 1 ▸ LinearMap.mem_range_self _ x
  obtain ⟨w, hw, hxw⟩ := exists_setDiff_small U ν hδ (Λ := {x | S.bd x ∈ ({c} : Set _)})
    (fun T x hx x' _ _ h => h.bd_eq.symm.trans hx) hz fun B hB => by
      by_contra h0
      obtain ⟨B', b, hb, hB', rfl⟩ := exists_erase_of_setDiff_ne_zero h0
      have h1 : (B'.erase b).card = 0 := by
        rw [Finset.card_erase_of_mem hb, (mem_chainsOn.1 hz B' hB').1]
      exact hB (by simp [Finset.card_eq_zero.1 h1])
  rw [← range_chainsToSets] at hw
  obtain ⟨w, rfl⟩ := hw
  -- the chain on small blobs
  have hy : chainsToSets U {c} ν 1 (x - (U.blobComplex {c}).d 2 1 w) ∈
      chainsOn {B | B.card = 1 ∧ (B : Set (Names X)) ⊆ smallBlobs ν δ}
        ((blobCuts U ν).labels {x | S.bd x ∈ ({c} : Set _)}) := fun B hB => by
    have h1 := range_chainsToSets (U := U) (C := {c}) ν 1 ▸
      LinearMap.mem_range_self (chainsToSets U {c} ν 1) (x - (U.blobComplex {c}).d 2 1 w)
    refine ⟨⟨(mem_chainsOn.1 h1 B hB).1, by_contra fun h => hB ?_⟩, (mem_chainsOn.1 h1 B hB).2⟩
    rw [map_sub, Finsupp.sub_apply, ← setDiff_chainsToSets, hxw B h, sub_self]
  have key := map_mem_of_mem_chainsOn (f := φ ∘ₗ g) (S := ⊥)
    (fun B hB v hv => (Submodule.mem_bot K).2 (hsmall B hB.1 hB.2 v hv)) hy
  have h1 : φ (x - (U.blobComplex {c}).d 2 1 w) = 0 :=
    (congrArg φ (LinearMap.congr_fun hg _)).symm.trans ((Submodule.mem_bot K).1 key)
  have h2 : φ ((U.blobComplex {c}).d 2 1 w) = 0 := by
    have := (U.blobComplex {c}).d_comp_d_assoc 2 1 0 (U.toSkeinModule c)
    exact congr(ModuleCat.Hom.hom $this w).trans (by simp)
  rw [map_sub, h2, sub_zero] at h1
  exact h1

end PLBlob.LocalRelations
