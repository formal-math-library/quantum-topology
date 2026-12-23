import Canon.Lemmas.FurtherProofs.BlobAction.AddedEntries
import Canon.Lemmas.StatementNotions.PLBlobMaps.Functoriality
import Canon.Lemmas.StatementNotions.PLFields.Homeomorphisms

/-!
# Gluing is injective

The blob complex of a manifold embeds into that of a manifold glued from it.

## Main results

* `PLBlob.LocalRelations.push_injective`
-/

open Function

universe w

noncomputable section

namespace PLBlob.LocalRelations

open FurtherProofs.BlobAction (entries_reorder)
open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}
  {X W : Manifold (n + 1)} {h : GluingSequence X W} {C : Set (S.Field X.boundary)}
  {C' : Set (S.Field W.boundary)}

/-- The labels of the blobs of `X`, read off from labels of the same blobs of `W`. -/
def pullLabels (h : GluingSequence X W) (v' : ∀ b : Blob W, S.Field b.ball →₀ K) (b : Blob X) :
    S.Field b.ball →₀ K :=
  (v' (b.push h.isPart_proj)).mapDomain (S.map (b.pushHomeo h.isPart_proj).symm)

theorem mapDomain_map_symm {Y Z : Manifold (n + 1)} (e : Y.Homeo Z) (u : S.Field Y →₀ K) :
    (u.mapDomain (S.map e)).mapDomain (S.map e.symm) = u := by
  rw [← Finsupp.mapDomain_comp]
  exact (Finsupp.mapDomain_congr fun x _ => S.map_map_symm e.symm x).trans Finsupp.mapDomain_id

theorem pullLabels_pushLabels (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
    pullLabels h (S.pushLabels h.proj v) = v := funext fun b => by
  rw [pullLabels, pushLabels_push, mapDomain_map_symm]

open Classical in
/-- The diagram on `X` from which a diagram on `W` is glued, if there is one. -/
def unglue (U : LocalRelations S K) (h : GluingSequence X W) (C : Set (S.Field X.boundary)) {m : ℕ}
    (B' : Fin m ↪ Blob W) (w : S.Field W) (v' : ∀ b : Blob W, S.Field b.ball →₀ K) :
    (U.blobComplex C).X m :=
  if e : ∃ (B : Fin m ↪ Blob X) (x : S.Field X), B.trans (pushEmb h) = B' ∧ S.Splits h w x ∧
      S.IsCut (entries B) x ∧ S.bd x ∈ C then
    U.chain C e.choose e.choose_spec.choose (pullLabels h v') else 0

theorem unglue_eq {m : ℕ} {B : Fin m ↪ Blob X} {w : S.Field W} {x : S.Field X}
    (hw : S.Splits h w x) (hx : S.IsCut (entries B) x) (hC : S.bd x ∈ C)
    (v' : ∀ b : Blob W, S.Field b.ball →₀ K) :
    unglue U h C (B.trans (pushEmb h)) w v' = U.chain C B x (pullLabels h v') := by
  have e : ∃ (B' : Fin m ↪ Blob X) (x : S.Field X), B'.trans (pushEmb h) = B.trans (pushEmb h) ∧
      S.Splits h w x ∧ S.IsCut (entries B') x ∧ S.bd x ∈ C := ⟨B, x, rfl, hw, hx, hC⟩
  rw [unglue, dif_pos e]
  have hx' : e.choose_spec.choose = x :=
    S.restricts_unique e.choose_spec.choose_spec.2.1.restricts_proj hw.restricts_proj
  have h1 : e.choose = B := DFunLike.ext _ _ fun i =>
    (pushEmb h).injective (DFunLike.congr_fun e.choose_spec.choose_spec.1 i)
  rw [hx', h1]

theorem unglue_eq_zero {m : ℕ} {B' : Fin m ↪ Blob W} {w : S.Field W}
    (hB : ¬∃ (B : Fin m ↪ Blob X) (x : S.Field X), B.trans (pushEmb h) = B' ∧ S.Splits h w x ∧
      S.IsCut (entries B) x ∧ S.bd x ∈ C) (v' : ∀ b : Blob W, S.Field b.ball →₀ K) :
    unglue U h C B' w v' = 0 := dif_neg hB

theorem minimal_pushEmb_iff {m : ℕ} {B : Fin m ↪ Blob X} {b : Blob X} :
    Minimal (· ∈ entries (B.trans (pushEmb h))) (b.push h.isPart_proj) ↔
      Minimal (· ∈ entries B) b := by
  have hm (a : Blob X) : a.push h.isPart_proj ∈ entries (B.trans (pushEmb h)) ↔ a ∈ entries B := by
    rw [entries, ← Finset.map_map]
    exact Finset.mem_map' (pushEmb h)
  have hm' (c : Blob W) (hc : c ∈ entries (B.trans (pushEmb h))) :
      ∃ a ∈ entries B, a.push h.isPart_proj = c := by
    rw [entries, ← Finset.map_map] at hc
    exact Finset.mem_map.1 hc
  refine ⟨fun hb => ⟨(hm b).1 hb.1, fun a ha hab => (Blob.push_le_push_iff h.isPart_proj).1
    (hb.2 ((hm a).2 ha) ((Blob.push_le_push_iff h.isPart_proj).2 hab))⟩, fun hb =>
      ⟨(hm b).2 hb.1, fun c hc hcb => ?_⟩⟩
  obtain ⟨a, ha, rfl⟩ := hm' c hc
  exact (Blob.push_le_push_iff h.isPart_proj).2 (hb.2 ha ((Blob.push_le_push_iff _).1 hcb))

theorem exists_of_minimal_entries {m : ℕ} {B : Fin m ↪ Blob X} {c : Blob W}
    (hc : Minimal (· ∈ entries (B.trans (pushEmb h))) c) :
    ∃ b, Minimal (· ∈ entries B) b ∧ b.push h.isPart_proj = c := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hc.1
  exact ⟨B i, minimal_pushEmb_iff.1 hc, rfl⟩

/-- A field with another restriction to a blob of `X` can be glued from `X`, too. -/
theorem splits_replace {Q : Finset (Blob X)} {x : S.Field X} {w : S.Field W}
    (hw : S.Splits h w x) (hx : S.IsCut Q x) {b : Blob X}
    (hb : Minimal (· ∈ Q) b) (e : S.Field (b.push h.isPart_proj).ball) :
    S.Splits h (S.replace (b.push h.isPart_proj) e w)
      (S.replace b (S.map (b.pushHomeo h.isPart_proj).symm e) x) := by
  obtain ⟨w', hw', hb'⟩ := S.exists_splits h hw
    (bd_replace b (S.map (b.pushHomeo h.isPart_proj).symm e) x).symm
  have := SystemOfFields.replace_push (S := S) (w := w) (w' := w') h.isPart_proj hx hb
    (S.map (b.pushHomeo h.isPart_proj).symm e) (R := Q.map (pushEmb h))
    (hx.push hw fun b hb => Finset.mem_map.1 hb) (Finset.mem_map_of_mem (pushEmb h) hb.1)
    (hw.sameOutside hw' (bd_replace b _ x).symm) hw.restricts_proj hw'.restricts_proj
  rw [S.map_map_symm] at this
  rwa [this]

theorem isDiagram_pullLabels {m : ℕ} {B : Fin m ↪ Blob X} {w : S.Field W} {x : S.Field X}
    (hw : S.Splits h w x) (hx : S.IsCut (entries B) x) (hC : S.bd x ∈ C)
    {v' : ∀ b : Blob W, S.Field b.ball →₀ K}
    (hv : ∀ t, Minimal (· ∈ entries (B.trans (pushEmb h))) t → v' t ∈ U.relOn t w) :
    U.IsDiagram C (entries B) x (pullLabels h v') := by
  refine ⟨⟨hx, hC⟩, fun t ht => ?_⟩
  have := hv _ (minimal_pushEmb_iff.2 ht)
  rw [U.relOn_push h.isPart_proj hw.restricts_proj hx ht.1] at this
  obtain ⟨u, hu, hu'⟩ := this
  rw [pullLabels, ← hu']
  have := mapDomain_map_symm (S := S) (t.pushHomeo h.isPart_proj) u
  exact (congrArg (· ∈ U.relOn t x) this).mpr hu

theorem isMultilinear_unglue {m : ℕ} (B' : Fin m ↪ Blob W) :
    U.IsMultilinear C' (entries B') (unglue U h C B') := by
  classical
  intro w v' hw
  by_cases H : ∃ (B : Fin m ↪ Blob X) (x : S.Field X), B.trans (pushEmb h) = B' ∧ S.Splits h w x ∧
      S.IsCut (entries B) x ∧ S.bd x ∈ C
  · obtain ⟨B, x, rfl, hx, hQ, hxC⟩ := H
    have hd := isDiagram_pullLabels hx hQ hxC hw.2
    refine ⟨fun v'' hv => ?_, fun t' ht' => ?_⟩
    · rw [unglue_eq hx hQ hxC, unglue_eq hx hQ hxC]
      refine congrArg (gen (U.labels C) B subset_rfl) (diagram_congr fun t ht => ?_)
      rw [pullLabels, pullLabels, hv _ (minimal_pushEmb_iff.2 ht)]
    · obtain ⟨t, ht, rfl⟩ := exists_of_minimal_entries ht'
      refine ⟨fun e => ?_, ?_⟩
      · rw [unglue_eq (splits_replace hx hQ ht e) (hQ.replace ht _)
          ((bd_replace t _ x).symm ▸ hxC), unglue_eq hx hQ hxC]
        exact congrArg (gen (U.labels C) B subset_rfl) (diagram_replace hd ht _)
      · obtain ⟨g, hg⟩ := exists_linearMap hd ht
        refine ⟨gen (U.labels C) B subset_rfl ∘ₗ g ∘ₗ
          (Finsupp.lmapDomain K K (S.map (t.pushHomeo h.isPart_proj).symm)).restrict
            fun u hu => ?_, fun u => ?_⟩
        · have hu' := (isDiagram_pullLabels hx hQ hxC (hw.update (t := t.push _) hu).2).2 t ht
          rwa [pullLabels, update_self] at hu'
        · rw [unglue_eq hx hQ hxC]
          refine (congrArg (gen (U.labels C) B subset_rfl) ((hg _).trans
            (diagram_congr fun s hs => ?_)))
          rw [pullLabels]
          obtain rfl | hst := eq_or_ne s t
          · rw [update_self, update_self]
            rfl
          · rw [update_of_ne hst, update_of_ne ((Blob.push_injective h.isPart_proj).ne hst)]
            rfl
  · have H0 (v'' : ∀ b : Blob W, S.Field b.ball →₀ K) := unglue_eq_zero (U := U) H v''
    refine ⟨fun v'' hv => (H0 _).trans (H0 _).symm, fun t' ht' => ⟨fun e => ?_, 0, fun u =>
      (H0 _).symm⟩⟩
    refine (unglue_eq_zero ?_ _).trans (H0 _).symm
    rintro ⟨B, x, rfl, hx, hQ, hxC⟩
    obtain ⟨t, ht, rfl⟩ := exists_of_minimal_entries ht'
    have := splits_replace hx hQ ht (S.restrict (t.push h.isPart_proj) w)
    rw [hw.1.1.replace_replace ht' rfl, hw.1.1.replace_restrict_self ht'] at this
    exact H ⟨B, _, rfl, this, hQ.replace ht _, (bd_replace t _ x).symm ▸ hxC⟩

/-- Reordering the blobs multiplies by the sign of the permutation. -/
theorem chain_reorder {m : ℕ} (B : Fin m ↪ Blob X) (σ : Equiv.Perm (Fin m)) (x v) :
    U.chain C (reorder B σ) x v = (Equiv.Perm.sign σ : ℤ) • U.chain C B x v :=
  (gen_diagram (entries_reorder B σ)).symm.trans
    (gen_reorder (U.labels C) B σ subset_rfl _)

theorem res_diagram {Q Q' : Finset (Blob W)} (e : Q = Q') (hQ : Q ⊆ Q') (w v') :
    res (U.labels C') hQ (U.diagram C' Q' w v') = U.diagram C' Q w v' := by
  subst e
  exact res_refl (U.labels C') _ _

theorem unglue_reorder {m : ℕ} (B' : Fin m ↪ Blob W) (σ : Equiv.Perm (Fin m)) (w v') :
    unglue U h C (reorder B' σ) w v' = (Equiv.Perm.sign σ : ℤ) • unglue U h C B' w v' := by
  by_cases H : ∃ (B : Fin m ↪ Blob X) (x : S.Field X), B.trans (pushEmb h) = B' ∧ S.Splits h w x ∧
      S.IsCut (entries B) x ∧ S.bd x ∈ C
  · obtain ⟨B, x, rfl, hx, hQ, hxC⟩ := H
    rw [unglue_eq hx hQ hxC, ← chain_reorder]
    exact unglue_eq (B := reorder B σ) hx
      ((entries_reorder B σ).symm ▸ hQ) hxC v'
  · rw [unglue_eq_zero H, smul_zero, unglue_eq_zero]
    rintro ⟨B, x, hB, hx, hQ, hxC⟩
    refine H ⟨reorder B σ.symm, x, DFunLike.ext _ _ fun i => ?_, hx,
      (entries_reorder B σ.symm).symm ▸ hQ, hxC⟩
    exact (DFunLike.congr_fun hB (σ.symm i)).trans (congrArg B' (σ.apply_symm_apply i))

/-- **Gluing is injective.** -/
theorem push_injective (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C') (m : ℕ) :
    Injective ((U.push h hC : U.blobComplex C ⟶ U.blobComplex C').f m) := by
  choose g hg using fun B' : Fin m ↪ Blob W =>
    (isMultilinear_unglue (U := U) (h := h) (C := C) (C' := C') B').exists_lift
  let r : (U.blobComplex C').X m →ₗ[K] (U.blobComplex C).X m :=
    SignedTuples.lift (V := U.labels C') g fun B' σ y => by
      refine LinearMap.congr_fun (f := g (reorder B' σ) ∘ₗ res (U.labels C') (entries_subset _ B'))
        (g := (Equiv.Perm.sign σ : ℤ) • g B') (labels_hom_ext fun w v' hw => ?_) y
      have he := entries_reorder B' σ
      have hw' : U.IsDiagram C' (entries (reorder B' σ)) w v' := by rwa [he]
      exact (congrArg (g (reorder B' σ)) (res_diagram he _ w v')).trans ((hg _ w v' hw').trans
        ((unglue_reorder B' σ w v').trans (congrArg _ (hg B' w v' hw).symm)))
  refine LeftInverse.injective (g := r) fun y => ?_
  refine LinearMap.congr_fun (f := r ∘ₗ ((U.push h hC).f m).hom) (g := .id)
    (chains_hom_ext fun B x v hx => ?_) y
  obtain ⟨w, hw, hwC⟩ := hC x hx.1.2
  have hd : U.IsDiagram C' (entries (B.trans (pushEmb h))) w (S.pushLabels h.proj v) :=
    isDiagram_of_isImage hC hx hw ((isImage_iff h.isPart_proj).2 fun _ => ⟨rfl, rfl⟩)
  refine (congrArg r (push_chain U h hC hx hw)).trans ?_
  refine (SignedTuples.lift_gen (V := U.labels C') g _ _ subset_rfl _).trans ?_
  refine (congrArg (g _) (res_refl (U.labels C') _ _)).trans ((hg _ w _ hd).trans ?_)
  rw [unglue_eq hw hx.1.1 hx.1.2, pullLabels_pushLabels]
  rfl

end PLBlob.LocalRelations

end
