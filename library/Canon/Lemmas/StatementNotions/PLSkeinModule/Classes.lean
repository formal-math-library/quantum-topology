/-
Classes of fields in skein modules.
-/
import Canon.Lemmas.StatementNotions.PLCollar.Examples
import Canon.StatementNotions.PLSkeinModule

/-!
# Classes of fields in skein modules

## Main results

* `PLBlob.exists_quotient_equiv`: relations that identify generators with the same value.
* `PLBlob.LocalRelations.sub_mem_relations`: a field can be changed on an embedded ball.
* `PLBlob.LocalRelations.relations_eq_comap`: the relations on a ball.
* `PLBlob.LocalRelations.relations_eq_bot`: the relations on the empty manifold.
-/

open Function PLTopology

universe w

noncomputable section

/-- A free module modulo relations that identify the generators with the same value under `f`, and
no others, is the free module on the values. -/
theorem PLBlob.exists_quotient_equiv {α β K : Type*} [CommRing K] {N : Submodule K (α →₀ K)}
    {f : α → β} (hf : Surjective f) (hN : N ≤ LinearMap.ker (Finsupp.lmapDomain K K f))
    (h : ∀ x y, f x = f y → .single x 1 - .single y 1 ∈ N) :
    ∃ e : ((α →₀ K) ⧸ N) ≃ₗ[K] β →₀ K, ∀ x, e (N.mkQ (.single x 1)) = .single (f x) 1 := by
  let g (b : β) : (α →₀ K) ⧸ N := N.mkQ (.single (surjInv hf b) 1)
  have hg : N.mkQ = Finsupp.linearCombination K g ∘ₗ Finsupp.lmapDomain K K f :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Eq.symm <|
      (congrArg (Finsupp.linearCombination K g) Finsupp.mapDomain_single).trans <|
        (Finsupp.linearCombination_single ..).trans <| (one_smul ..).trans <|
          (Submodule.Quotient.eq N).2 (h _ _ (surjInv_eq hf _))
  have hN' : N = LinearMap.ker (Finsupp.lmapDomain K K f) := hN.antisymm fun u hu =>
    (Submodule.Quotient.mk_eq_zero N).1 <| (LinearMap.congr_fun hg u).trans <|
      (congrArg (Finsupp.linearCombination K g) hu).trans (map_zero _)
  exact ⟨(Submodule.quotEquivOfEq _ _ hN').trans
    (LinearMap.quotKerEquivOfSurjective _ (Finsupp.mapDomain_surjective hf)), fun x =>
      Finsupp.mapDomain_single⟩

namespace PLBlob.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) {c : S.Field X.boundary}

/-- **A field can be changed on an embedded ball**: fields that agree outside the ball and whose
difference on the ball is a local relation are equivalent. -/
theorem sub_mem_relations {M M' : Manifold (n + 1)} {N : Manifold n} {a : M → X}
    {b : M' → X} {s : N → M.boundary} {s' : N → M'.boundary} (h : IsCover a b s s') (hM : M.IsBall)
    {x x' : {x : S.Field X // S.bd x = c}} {y y' : S.Field M} {r : S.Field M'}
    (hy : .single y 1 - .single y' 1 ∈ U.rel M hM (S.bd y)) (hx : S.Restricts a x.1 y)
    (hr : S.Restricts b x.1 r) (hx' : S.Restricts a x'.1 y') (hr' : S.Restricts b x'.1 r) :
    .single x 1 - .single x' 1 ∈ U.relations c := by
  classical
  obtain rfl | hne := eq_or_ne y y'
  · obtain rfl := Subtype.ext (SystemOfFields.eq_of_restricts₂ h.mem_or_mem hx hr hx' hr')
    rw [sub_self]
    exact zero_mem _
  obtain ⟨Z, i, j, hij⟩ := exists_isSum M M'
  have hi : (gluingOfCover hij h).proj ∘ i = a := funext (gluingOfCover_proj_left hij h)
  have hj : (gluingOfCover hij h).proj ∘ j = b := funext (gluingOfCover_proj_right hij h)
  refine Submodule.subset_span ⟨M, M', Z, i, j, gluingOfCover hij h, hM, S.bd y, _, r,
    fun z => if z = y then x else x', hij, hi.symm ▸ h.injective_left, hj.symm ▸ h.injective_right,
    hy, fun z hz => ?_, ?_⟩
  · beta_reduce
    rw [hi, hj]
    rcases Finset.mem_union.1 (Finsupp.support_sub hz) with hz | hz <;>
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hz)
    · rw [if_pos rfl]
      exact ⟨hx, hr⟩
    · rw [if_neg hne.symm]
      exact ⟨hx', hr'⟩
  · rw [sub_eq_add_neg, ← Finsupp.single_neg, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, if_pos rfl, if_neg hne.symm, Finsupp.single_neg, ← sub_eq_add_neg]

/-- The local relations on a ball are the given ones. -/
theorem relations_eq_comap (hX : X.IsBall) :
    U.relations c = (U.rel X hX c).comap (Finsupp.lmapDomain K K Subtype.val) := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun w hw => ?_
  · rintro _ ⟨B, R, M, i, j, g, hB, b, u, r, glued, hij, -, -, hu, h, rfl⟩
    refine (Finsupp.mapDomain_comp (f := glued) (g := Subtype.val) (v := u)).subst
      (motive := (· ∈ U.rel X hX c)) ?_
    exact U.ideal hB hX (.glue g (.homeo (.refl _))) r (fun y => (glued y).1) hij hu fun y hy =>
      ⟨(h y hy).1, (h y hy).2, (glued y).2⟩
  · obtain rfl | ⟨x₀, -⟩ := w.support.eq_empty_or_nonempty.imp_left Finsupp.support_eq_empty.1
    · exact zero_mem _
    let glued (y : S.Field X) : {x : S.Field X // S.bd x = c} :=
      if h : S.bd y = c then ⟨y, h⟩ else x₀
    have hg (x : {x : S.Field X // S.bd x = c}) : glued x.1 = x := dif_pos x.2
    have hE : IsCover (id : X → X) (isEmptyElim : Manifold.empty (n + 1) → X)
        (isEmptyElim : Manifold.empty n → _) isEmptyElim :=
      ⟨isPL_id, isPL_of_isEmpty _, injective_id, injective_of_subsingleton _,
        fun x => .inl ⟨x, rfl⟩, isPL_of_isEmpty _, isPL_of_isEmpty _, injective_of_subsingleton _,
        injective_of_subsingleton _, fun _ => isEmptyElim⟩
    obtain ⟨Z, i, j, hij⟩ := exists_isSum X (Manifold.empty (n + 1))
    obtain ⟨r⟩ := S.nonempty_field (.empty (n + 1)) le_rfl inferInstance
    have hi : (gluingOfCover hij hE).proj ∘ i = id := funext (gluingOfCover_proj_left hij hE)
    refine Submodule.subset_span ⟨X, .empty _, Z, i, j, gluingOfCover hij hE, hX, c, _, r, glued,
      hij, hi.symm ▸ injective_id, injective_of_subsingleton _, hw, fun y hy => ?_, ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
      exact ⟨hi.symm ▸ (hg x).symm ▸ S.restricts_id x.1, SystemOfFields.restricts_of_isEmpty _ _ _⟩
    · exact (Finsupp.mapDomain_comp ..).symm.trans
        ((congrArg (w.mapDomain ·) (funext hg)).trans Finsupp.mapDomain_id)

/-- There are no relations on the empty manifold. -/
theorem relations_eq_bot [IsEmpty X] : U.relations c = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨B, R, M, i, j, g, ⟨e⟩, -⟩
  exact isEmptyElim (g.proj (i (e.symm ⟨0, le_rfl, zero_le_one⟩)))

end PLBlob.LocalRelations

end
