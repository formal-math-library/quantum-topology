import Canon.Lemmas.StatementNotions.ChainPairing.Units
import Canon.Lemmas.StatementNotions.PLBlobLabels.Empty
import Canon.StatementNotions.PLBlobMaps

/-!
# Functoriality of the maps of blob complexes

The chain map given by a gluing decomposition depends only on the map of the decomposition.  Hence
gluing is functorial: natural with respect to homeomorphisms, and associative.

## Main results

* `PLBlob.LocalRelations.push_eq_id`, `PLBlob.LocalRelations.push_comp_push`,
  `PLBlob.LocalRelations.push_comp_push_eq`: functoriality.
* `PLBlob.LocalRelations.pairing_sum_comp_push`: gluing two manifolds.
-/

open Function CategoryTheory MonoidalCategory PLTopology FieldTheoryResults.BlobAction

universe w

noncomputable section

namespace PLBlob

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X W V : Manifold (n + 1)}

namespace SystemOfFields

variable {K : Type w} [AddCommMonoid K] {m : ℕ} {B : Fin m → Blob X}
  {v : ∀ b : Blob X, S.Field b.ball →₀ K}

/-- Blobs with labels are their own images under the identity. -/
theorem isImage_id : S.IsImage id B v B v := fun i => ⟨.refl _, rfl, by
  have : S.map (.refl (B i).ball.carrier) = id := funext fun x => S.map_refl x
  rw [this, Finsupp.mapDomain_id]⟩

/-- Images of images. -/
theorem IsImage.comp {p : X → W} {q : W → V} {B' : Fin m → Blob W} {v'} {B'' : Fin m → Blob V} {v''}
    (h' : S.IsImage q B' v' B'' v'') (h : S.IsImage p B v B' v') :
    S.IsImage (q ∘ p) B v B'' v'' := fun i => by
  obtain ⟨e, he, hv⟩ := h i
  obtain ⟨e', he', hv'⟩ := h' i
  refine ⟨e.trans e', funext fun x => ?_, ?_⟩
  · exact (congrFun he' (e x)).trans (congrArg q (congrFun he x))
  · rw [hv', hv, ← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun x _ => (S.map_trans e e' x).symm

/-- The images under `q ∘ p` are the images under `q` of the images under `p`. -/
theorem IsImage.of_comp {p : X → W} {q : W → V} {B' : Fin m → Blob W} {v'} {B'' : Fin m → Blob V}
    {v''} (h'' : S.IsImage (q ∘ p) B v B'' v'') (h : S.IsImage p B v B' v') :
    S.IsImage q B' v' B'' v'' := fun i => by
  obtain ⟨e, he, hv⟩ := h i
  obtain ⟨e'', he'', hv''⟩ := h'' i
  refine ⟨e.symm.trans e'', funext fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e y
    refine (congrArg ((B'' i).map ∘ e'') (e.symm_apply_apply x)).trans ?_
    exact (congrFun he'' x).trans (congrArg q (congrFun he x)).symm
  · rw [hv'', hv, ← Finsupp.mapDomain_comp]
    refine Finsupp.mapDomain_congr fun x _ => ?_
    rw [comp_apply, S.map_trans, S.restricts_homeo_iff.1 (S.restricts_map_symm e x)]

end SystemOfFields

namespace LocalRelations

open SystemOfFields SignedTuples

variable {K : Type w} [CommRing K] {U : LocalRelations S K} {C : Set (S.Field X.boundary)}
  {C' : Set (S.Field W.boundary)} {C'' : Set (S.Field V.boundary)}

/-- The value of the map of blob complexes, if the map of the gluing decomposition is known. -/
theorem push_chain_of_isImage {h : GluingSequence X W} (hC) {m : ℕ} {B : Fin m ↪ Blob X}
    {B' : Fin m ↪ Blob W} {x v w v'} (hx : U.IsDiagram C (entries B) x v)
    (hw : S.Restricts h.proj w x) (hB : S.IsImage h.proj B v B' v') :
    (U.push h hC).f m (U.chain C B x v) = U.chain C' B' w v' :=
  (U.isPushMap_push h hC).f_chain hx hw hB

/-- Gluing depends only on the map of the gluing decomposition. -/
theorem push_eq_push {h h' : GluingSequence X W} (e : h.proj = h'.proj) (hC hC') :
    (U.push h hC : U.blobComplex C ⟶ U.blobComplex C') = U.push h' hC' :=
  blobComplex_hom_ext fun B x v hx => by
    obtain ⟨w, hw, -⟩ := hC' x hx.1.2
    have hB := (isImage_iff h'.isPart_proj (B := B) (v := v) (B' := B.trans (pushEmb h'))
      (v' := S.pushLabels h'.proj v)).2 fun _ => ⟨rfl, rfl⟩
    refine (push_chain_of_isImage hC hx ?_ ?_).trans
      (push_chain_of_isImage hC' hx hw.restricts_proj hB).symm
    · rw [e]
      exact hw.restricts_proj
    · rw [e]
      exact hB

/-- The identity gives the identity. -/
theorem push_eq_id {h : GluingSequence X X} (e : h.proj = id) (hC) :
    (U.push h hC : U.blobComplex C ⟶ U.blobComplex C) = 𝟙 _ :=
  blobComplex_hom_ext fun _ _ _ hx => push_chain_of_isImage hC hx (e ▸ S.restricts_id _)
    (e ▸ isImage_id)

/-- Gluing blob diagrams gives blob diagrams. -/
theorem isDiagram_of_isImage {h : GluingSequence X W}
    (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C') {m : ℕ} {B : Fin m ↪ Blob X}
    {B' : Fin m ↪ Blob W} {x v w v'} (hx : U.IsDiagram C (entries B) x v) (hw : S.Splits h w x)
    (hB : S.IsImage h.proj B v B' v') : U.IsDiagram C' (entries B') w v' := by
  rw [isImage_iff h.isPart_proj] at hB
  have := isDiagram_push (R := entries B') hC (fun b => by simp [(hB _).1]) hx hw
  refine ⟨this.1, fun t ht => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ht.1
  exact (hB i).2 ▸ this.2 _ ht

/-- The value of two gluings, one after the other.  It only depends on the composite map. -/
theorem push_comp_push_chain {h : GluingSequence X W} {h' : GluingSequence W V}
    (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C') (hC') {m : ℕ} {B : Fin m ↪ Blob X}
    {B' : Fin m ↪ Blob V} {x v z v'} (hx : U.IsDiagram C (entries B) x v)
    (hz : S.Restricts (h'.proj ∘ h.proj) z x) (hB : S.IsImage (h'.proj ∘ h.proj) B v B' v') :
    ((U.push h hC : _ ⟶ U.blobComplex C') ≫ U.push h' hC').f m (U.chain C B x v) =
      U.chain C'' B' z v' := by
  obtain ⟨w, hw, hwC⟩ := hC x hx.1.2
  obtain ⟨z', hz', -⟩ := hC' w hwC
  obtain rfl := S.eq_of_restricts_surjective (h'.proj_surjective.comp h.proj_surjective) hz
    (S.restricts_comp hz'.restricts_proj hw.restricts_proj)
  have h₁ := (isImage_iff h.isPart_proj (B := B) (v := v) (B' := B.trans (pushEmb h))
    (v' := S.pushLabels h.proj v)).2 fun _ => ⟨rfl, rfl⟩
  exact (congrArg ((U.push h' hC').f _) (push_chain_of_isImage hC hx hw.restricts_proj h₁)).trans
    (push_chain_of_isImage hC' (isDiagram_of_isImage hC hx hw h₁) hz'.restricts_proj
      (hB.of_comp h₁))

/-- Gluing is natural with respect to homeomorphisms: two ways to glue in two steps agree if the
composite maps do. -/
theorem push_comp_push_eq {W' : Manifold (n + 1)} {D : Set (S.Field W'.boundary)}
    {h : GluingSequence X W} {h' : GluingSequence W V} {k : GluingSequence X W'}
    {k' : GluingSequence W' V} (e : h'.proj ∘ h.proj = k'.proj ∘ k.proj) (hC hC' hD hD') :
    (U.push h hC : U.blobComplex C ⟶ U.blobComplex C') ≫ U.push h' hC' =
      (U.push k hD : _ ⟶ U.blobComplex D) ≫ (U.push k' hD' : _ ⟶ U.blobComplex C'') :=
  blobComplex_hom_ext fun B x v hx => by
    obtain ⟨w, hw, hwC⟩ := hC x hx.1.2
    obtain ⟨z, hz, -⟩ := hC' w hwC
    have hz := S.restricts_comp hz.restricts_proj hw.restricts_proj
    have hB := (isImage_iff (h'.isPart_proj.comp h.isPart_proj) (B := B) (v := v)
      (B' := B.trans (Blob.pushEmb (h'.isPart_proj.comp h.isPart_proj)).toEmbedding)
        (v' := S.pushLabels (h'.proj ∘ h.proj) v)).2 fun _ => ⟨rfl, rfl⟩
    exact (push_comp_push_chain hC hC' hx hz hB).trans
      (push_comp_push_chain hD hD' hx (e ▸ hz) (e ▸ hB)).symm

/-- Gluing is associative. -/
theorem push_comp_push {h : GluingSequence X W} {h' : GluingSequence W V} {h'' : GluingSequence X V}
    (e : h''.proj = h'.proj ∘ h.proj) (hC hC' hC'') :
    (U.push h hC : U.blobComplex C ⟶ U.blobComplex C') ≫ U.push h' hC' =
      (U.push h'' hC'' : U.blobComplex C ⟶ U.blobComplex C'') :=
  blobComplex_hom_ext fun B x v hx => by
    obtain ⟨z, hz, -⟩ := hC'' x hx.1.2
    have hB := (isImage_iff h''.isPart_proj (B := B) (v := v) (B' := B.trans (pushEmb h''))
      (v' := S.pushLabels h''.proj v)).2 fun _ => ⟨rfl, rfl⟩
    exact (push_comp_push_chain hC hC' hx (e ▸ hz.restricts_proj) (e ▸ hB)).trans
      (push_chain U h'' hC'' hx hz).symm

/-- A field is glued. -/
theorem IsPushMap.ofField_comp {h : GluingSequence X W} {f : U.blobComplex C ⟶ U.blobComplex C'}
    (hf : IsPushMap h f) {x : S.Field X} (hx : S.bd x ∈ C) {w} (hw : S.Restricts h.proj w x) :
    U.ofField C x ≫ f = U.ofField C' w :=
  (StatementNotions.ChainPairing.unitHom_comp _ _).trans <| congrArg _ <|
    hf.f_chain (isDiagram_empty (by simp) hx) hw nofun

/-- A field is taken to the glued field. -/
theorem ofField_comp_push {h : GluingSequence X W} (hC) {x : S.Field X} (hx : S.bd x ∈ C) {w}
    (hw : S.Restricts h.proj w x) :
    U.ofField C x ≫ U.push h hC = (U.ofField C' w : _ ⟶ U.blobComplex C') :=
  (U.isPushMap_push h hC).ofField_comp hx hw

section Sum

variable {Y Z : Manifold (n + 1)} {i : X → Z} {j : Y → Z} {D : Set (S.Field Y.boundary)}
  {E : Set (S.Field Z.boundary)}

/-- Two fields are united. -/
theorem IsSumMap.ofField_tensor_comp {f : U.blobComplex C ⊗ U.blobComplex D ⟶ U.blobComplex E}
    (hf : IsSumMap i j f) {x : S.Field X} {y : S.Field Y} {z : S.Field Z} (hx : S.bd x ∈ C)
    (hy : S.bd y ∈ D) (hxz : S.Restricts i z x) (hyz : S.Restricts j z y) :
    (U.ofField C x ⊗ₘ U.ofField D y) ≫ f = (λ_ _).hom ≫ U.ofField E z := by
  have h : pairing f (zero_add 0) (U.chain C .ofIsEmpty x 0) (U.chain D .ofIsEmpty y 0) =
      U.chain E .ofIsEmpty z 0 := by
    rw [hf.pairing_chain _ (isDiagram_empty (by simp) hx) (isDiagram_empty (by simp) hy) hxz hyz,
      Subsingleton.elim (append _ _ _ _) .ofIsEmpty]
    exact chain_congr nofun
  exact (StatementNotions.ChainPairing.unitHom_tensor_comp _ _ f).trans
    (congrArg (fun e => (λ_ _).hom ≫ ChainFactorization.unitHom e) h)

/-- The value of the union of two summands, followed by gluing.  It only depends on the maps of the
summands to the glued manifold. -/
theorem pairing_sum_comp_push (h : Manifold.IsSum i j) (hE) {s : GluingSequence Z W} (hC') {p q : ℕ}
    {B : Fin p ↪ Blob X} {B' : Fin q ↪ Blob Y} {B'' : Fin (p + q) ↪ Blob W} {x v y u w t}
    (hx : U.IsDiagram C (entries B) x v) (hy : U.IsDiagram D (entries B') y u)
    (hxw : S.Restricts (s.proj ∘ i) w x) (hyw : S.Restricts (s.proj ∘ j) w y)
    (hB : S.IsImage (s.proj ∘ i) B v (B'' ∘ Fin.castAdd q) t)
    (hB' : S.IsImage (s.proj ∘ j) B' u (B'' ∘ Fin.natAdd p) t) :
    pairing ((U.sum h hE : _ ⟶ U.blobComplex E) ≫ U.push s hC') rfl (U.chain C B x v)
      (U.chain D B' y u) = U.chain C' B'' w t := by
  obtain ⟨z, hxz, hyz⟩ := S.exists_sum h x y
  obtain ⟨hl, hr⟩ := (isImage_union_iff h (w := fun c => S.pushLabels i v c + S.pushLabels j u c)
    (B := B) (B' := B')).2 ⟨rfl, fun _ => rfl⟩
  rw [pairing_comp, U.pairing_sum_chain h hE rfl hx hy hxz hyz]
  refine push_chain_of_isImage hC' ?_ (S.restricts_sum h hxz hyz hxw hyw) ?_
  · rw [entries_append]
    exact isDiagram_union h hE (mem_join_sumEmb h) hx hy hxz hyz
  · have h₁ := hB.of_comp hl
    have h₂ := hB'.of_comp hr
    exact fun l => Fin.addCases h₁ h₂ l

end Sum

end LocalRelations

end PLBlob

end
