/-
Two ends of an oriented cobordism run along their common circles in the same direction.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Proofs.EdgeFlow
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.CircleVertexLink
import Canon.Lemmas.StringNet.GraphBimodule

/-!
# The common circles of the two ends

Let two surfaces closed by discs lie in an oriented 3-complex so that their triangles are the
triangles in one tetrahedron, the first oriented against the boundary and the second with it. When
every disc side of the first is an edge of the second, discs with one marked vertex have the same
sides in the same order.

## Main results

* `ShortProofs.TuraevViroExtended.exists_discDart_of_shared`
* `ShortProofs.TuraevViroExtended.disc_sides_of_orientations`
-/

open PreAbstractSimplicialComplex

namespace ShortProofs.TuraevViroExtended

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}

/-- A triangle to the left of a dart leads out of its third vertex, for the sign `ε` of the
surface. -/
theorem exists_leading_out (hQ : L.IsOrientation Q) (S : TuraevViro.DiscClosure K P v)
    {f : Fin n → Fin m} (hf : StrictMono f) (ε : Prop)
    (hfree : ∀ a ∈ K.faces, a.card = 3 →
      ∃! b, b ∈ L.faces ∧ a.image f ⊆ b ∧ b.card = 4)
    (hor : ∀ (t : Fin 3 → Fin n) (w : Fin m), StrictMono t → Finset.univ.image t ∈ K.faces →
      w ∉ Set.range (f ∘ t) → Finset.univ.image ![f (t 0), f (t 1), f (t 2), w] ∈ L.faces →
        (![f (t 0), f (t 1), f (t 2), w] ∈ Q ↔ (t ∈ P ↔ ε)))
    {d : K.Dart} {t : K.OrdTriangle} (h : S.face d = Sum.inl t) :
    ∃ c w, triangleVertices t = {d.1.1, d.1.2, c} ∧
      (ε → ![f d.1.1, f d.1.2, f c, w] ∈ Q) ∧ (¬ε → ![f d.1.2, f d.1.1, f c, w] ∈ Q) ∧
      ¬∃ u, (ε → ![f d.1.1, f d.1.2, u, f c] ∈ Q) ∧ (¬ε → ![f d.1.2, f d.1.1, u, f c] ∈ Q) := by
  classical
  obtain ⟨htf, htc⟩ := triangleVertices_mem t
  obtain ⟨i, hi⟩ := exists_eq_side S h
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) with hb
  have h3 : ((triangleVertices t).image f).card = 3 :=
    (Finset.card_image_of_injective _ hf.injective).trans htc
  have huniq := hfree _ htf htc
  obtain ⟨e, ⟨he, hte, hec⟩, -⟩ := huniq
  have himg : (triangleVertices t).image f = {f t.1.1, f t.1.2.1, f t.1.2.2} := by
    simp [triangleVertices, Finset.image_insert]
  obtain ⟨w, hw⟩ := exists_insert_eq_of_card_four hec (himg ▸ h3) (himg ▸ hte)
  subst hw
  set o : Fin 3 → Fin n := ![t.1.1, t.1.2.1, t.1.2.2] with ho
  have hmono : StrictMono o := Fin.strictMono_iff_lt_succ.2 fun k => by
    fin_cases k
    exacts [t.2.1, t.2.2.1]
  have hF : Finset.univ.image ![f (o 0), f (o 1), f (o 2), w] =
      {f t.1.1, f t.1.2.1, f t.1.2.2, w} := by
    ext a
    simp [o, Fin.exists_fin_succ, eq_comm]
  have hinj : Function.Injective ![f (o 0), f (o 1), f (o 2), w] := fun p q hpq =>
    (Finset.card_image_iff.1 (by rw [hF, hec]; rfl)) (Finset.mem_coe.2 (Finset.mem_univ p))
      (Finset.mem_coe.2 (Finset.mem_univ q)) hpq
  have himo : Finset.univ.image o = triangleVertices t := by
    ext a
    simp [o, triangleVertices, Fin.exists_fin_succ, eq_comm]
  have hwo : w ∉ Set.range (f ∘ o) := by
    rintro ⟨k, hk⟩
    fin_cases k
    · exact absurd (hinj (a₁ := 0) (a₂ := 3) hk) (by decide)
    · exact absurd (hinj (a₁ := 1) (a₂ := 3) hk) (by decide)
    · exact absurd (hinj (a₁ := 2) (a₂ := 3) hk) (by decide)
  have hiff := hor o w hmono (himo.symm ▸ htf) hwo (hF.symm ▸ he)
  -- the positive ordering of the tetrahedron that begins with the vertices of the triangle
  have key : (![f t.1.1, f t.1.2.1, f t.1.2.2, w] ∈ Q ↔ (o ∈ P ↔ ε)) ∧
      (![f t.1.2.1, f t.1.1, f t.1.2.2, w] ∈ Q ↔ ¬(o ∈ P ↔ ε)) := by
    refine ⟨hiff, ?_⟩
    have hs := hQ.comp_swap_mem_iff hinj (hF.symm ▸ he) (show (0 : Fin 4) ≠ 1 by decide)
    rw [hiff] at hs
    rw [← hs]
    refine iff_of_eq (congrArg (· ∈ Q) ?_)
    funext k
    fin_cases k <;> rfl
  set c := (t.side b (i + 1)).1.2
  have hpos : ∀ (x y : Fin n) (z : Fin n),
      (b = true → (x = t.1.1 ∧ y = t.1.2.1 ∧ z = t.1.2.2) ∨
        (x = t.1.2.1 ∧ y = t.1.2.2 ∧ z = t.1.1) ∨ (x = t.1.2.2 ∧ y = t.1.1 ∧ z = t.1.2.1)) →
      (b = false → (y = t.1.1 ∧ x = t.1.2.1 ∧ z = t.1.2.2) ∨
        (y = t.1.2.1 ∧ x = t.1.2.2 ∧ z = t.1.1) ∨ (y = t.1.2.2 ∧ x = t.1.1 ∧ z = t.1.2.1)) →
      (ε → ![f x, f y, f z, w] ∈ Q) ∧ (¬ε → ![f y, f x, f z, w] ∈ Q) := by
    intro x y z ht hf'
    have c1 : ∀ {p q r : Fin m}, ![p, q, r, w] ∈ Q → ![q, r, p, w] ∈ Q :=
      fun hh => mem_orientation_cycle hQ hh
    have hA : (o ∈ P ↔ ε) → ![f t.1.1, f t.1.2.1, f t.1.2.2, w] ∈ Q := key.1.2
    have hB : ¬(o ∈ P ↔ ε) → ![f t.1.2.1, f t.1.1, f t.1.2.2, w] ∈ Q := key.2.2
    by_cases hP : o ∈ P
    · rcases ht (decide_eq_true hP) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        refine ⟨fun hε => ?_, fun hε => ?_⟩
      all_goals
        first
        | exact hA (iff_of_true hP hε)
        | exact c1 (hA (iff_of_true hP hε))
        | exact c1 (c1 (hA (iff_of_true hP hε)))
        | exact hB fun hh => hε (hh.1 hP)
        | exact c1 (hB fun hh => hε (hh.1 hP))
        | exact c1 (c1 (hB fun hh => hε (hh.1 hP)))
    · rcases hf' (decide_eq_false hP) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        refine ⟨fun hε => ?_, fun hε => ?_⟩
      all_goals
        first
        | exact hA (iff_of_false hP hε)
        | exact c1 (hA (iff_of_false hP hε))
        | exact c1 (c1 (hA (iff_of_false hP hε)))
        | exact hB fun hh => hP (hh.2 hε)
        | exact c1 (hB fun hh => hP (hh.2 hε))
        | exact c1 (c1 (hB fun hh => hP (hh.2 hε)))
  have hverts : triangleVertices t = {d.1.1, d.1.2, c} := by
    rw [hi]
    exact triangleVertices_eq_side t b i
  have hsides : (ε → ![f d.1.1, f d.1.2, f c, w] ∈ Q) ∧
      (¬ε → ![f d.1.2, f d.1.1, f c, w] ∈ Q) := by
    refine hpos _ _ _ (fun hb' => ?_) fun hb' => ?_
    all_goals
      simp only [hi, c, hb']
      fin_cases i <;> simp [OrdTriangle.side, Dart.swap]
  have hf3 : (triangleVertices t).image f = {f d.1.1, f d.1.2, f c} := by
    simp [hverts, Finset.image_insert]
  refine ⟨c, w, hverts, hsides.1, hsides.2, ?_⟩
  rintro ⟨u, hu, hu'⟩
  have hall := hfree _ htf htc
  rw [hf3] at hall
  by_cases hε : ε
  · exact not_leads_in hQ (hsides.1 hε) hall ⟨u, hu hε⟩
  · refine not_leads_in hQ (hsides.2 hε) ?_ ⟨u, hu' hε⟩
    rwa [Finset.insert_comm]

variable (hQ : L.IsOrientation Q) (S : TuraevViro.DiscClosure K P v)
  (S' : TuraevViro.DiscClosure K' P' v') {f : Fin n → Fin m} {g : Fin n' → Fin m}
  (hf : StrictMono f) (hg : StrictMono g)
  (hfree : ∀ s : Finset (Fin m), s.card = 3 → s ∈ L.faces →
    ((∃! b, b ∈ L.faces ∧ s ⊆ b ∧ b.card = 4) ↔
      (∃ a ∈ K.faces, a.image f = s) ∨ ∃ a ∈ K'.faces, a.image g = s))
  (himg : ∀ a ∈ K.faces, a.image f ∈ L.faces) (himg' : ∀ a ∈ K'.faces, a.image g ∈ L.faces)
  (hcommon : ∀ a ∈ K.faces, ∀ a' ∈ K'.faces, a.image f = a'.image g → a.card ≤ 2)
  (hsrc : ∀ (t : Fin 3 → Fin n) (w : Fin m), StrictMono t → Finset.univ.image t ∈ K.faces →
    w ∉ Set.range (f ∘ t) → Finset.univ.image ![f (t 0), f (t 1), f (t 2), w] ∈ L.faces →
      (![f (t 0), f (t 1), f (t 2), w] ∈ Q ↔ t ∈ P))
  (htgt : ∀ (t : Fin 3 → Fin n') (w : Fin m), StrictMono t → Finset.univ.image t ∈ K'.faces →
    w ∉ Set.range (g ∘ t) → Finset.univ.image ![g (t 0), g (t 1), g (t 2), w] ∈ L.faces →
      (![g (t 0), g (t 1), g (t 2), w] ∈ Q ↔ t ∉ P'))

include hQ hf hg hfree himg himg' hcommon hsrc htgt

/-- **A shared disc side is a disc side in the same direction.** -/
theorem exists_discDart_of_shared {d : K.Dart} {j : ι} (hd : S.face d = Sum.inr j)
    {d' : K'.Dart} (h1 : g d'.1.1 = f d.1.1) (h2 : g d'.1.2 = f d.1.2) :
    ∃ j', S'.face d' = Sum.inr j' := by
  classical
  rcases hd' : S'.face d' with t' | j'
  swap
  · exact ⟨j', rfl⟩
  exfalso
  obtain ⟨t, ht⟩ := S.disc_opposite d j hd
  have hfK : ∀ a ∈ K.faces, a.card = 3 → ∃! b, b ∈ L.faces ∧ a.image f ⊆ b ∧ b.card = 4 :=
    fun a ha hc => (hfree _ ((Finset.card_image_of_injective _ hf.injective).trans hc)
      (himg a ha)).2 (Or.inl ⟨a, ha, rfl⟩)
  have hfK' : ∀ a ∈ K'.faces, a.card = 3 → ∃! b, b ∈ L.faces ∧ a.image g ⊆ b ∧ b.card = 4 :=
    fun a ha hc => (hfree _ ((Finset.card_image_of_injective _ hg.injective).trans hc)
      (himg' a ha)).2 (Or.inr ⟨a, ha, rfl⟩)
  obtain ⟨c, w, hcv, hQc, -, hcin⟩ := exists_leading_out hQ S hf True hfK
    (fun o u h3 h4 h5 h6 => by simpa using hsrc o u h3 h4 h5 h6) ht
  obtain ⟨c', w', hcv', -, hQc', hcin'⟩ := exists_leading_out hQ S' hg False hfK'
    (fun o u h3 h4 h5 h6 => by simpa using htgt o u h3 h4 h5 h6) hd'
  simp only [Dart.swap] at hQc hcin hcv
  simp only [h1, h2] at hQc' hcin'
  -- the two ends share no triangle
  have hne : f c ≠ g c' := fun he => by
    have e : (triangleVertices t).image f = (triangleVertices t').image g := by
      simp only [hcv, hcv', Finset.image_insert, Finset.image_singleton, h1, h2, he]
      exact Finset.insert_comm _ _ _
    exact absurd (hcommon _ (triangleVertices_mem t).1 _ (triangleVertices_mem t').1 e)
      (by rw [(triangleVertices_mem t).2]; norm_num)
  -- the third vertices of the free triangles that lead in
  have hin : ∀ z, (∃ u, ![f d.1.2, f d.1.1, u, z] ∈ Q) →
      (∀ x, ![f d.1.2, f d.1.1, z, x] ∉ Q) →
      ∃ t'', S'.face d'.swap = Sum.inl t'' ∧
        (triangleVertices t'').image g = {f d.1.2, f d.1.1, z} := by
    rintro z ⟨u, hu⟩ hout
    obtain ⟨hf3, h3⟩ := existsUnique_of_not_leads_out hQ hu hout
    obtain ⟨hxy, -, hxz, -, hyz, -⟩ := ne_of_mem_orientation hQ hu
    have hs3 : ({f d.1.2, f d.1.1, z} : Finset (Fin m)).card = 3 := by simp [hxy, hxz, hyz]
    rcases (hfree _ hs3 hf3).1 h3 with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
    · exfalso
      have hac : a.card = 3 := by
        rw [← Finset.card_image_of_injective a hf.injective, he, hs3]
      have hsub : ({d.1.1, d.1.2} : Finset (Fin n)) ⊆ a := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
          ← hf.injective.mem_finset_image, he]
        simp
      obtain ⟨r, hr⟩ := exists_triangle_of_mem_linkEdges (K := K) (x := d.1.1)
        (e := a.erase d.1.1) (mem_linkEdges.2 ⟨by
          rw [Finset.card_erase_of_mem (hsub (by simp)), hac], Finset.notMem_erase _ _,
          by rwa [Finset.insert_erase (hsub (by simp))]⟩)
      rw [Finset.insert_erase (hsub (by simp))] at hr
      rcases face_eq_or_face_swap_eq S (d := d) (t := r) (hr.symm ▸ hsub) with h | h
      · rw [hd] at h
        exact Sum.inr_ne_inl h
      · obtain rfl : t = r := Sum.inl_injective (ht.symm.trans h)
        have hz : f c ∈ ({f d.1.2, f d.1.1, z} : Finset (Fin m)) := by
          rw [← he, ← hr, hcv]
          simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        obtain ⟨-, n2, -, n4, -, -⟩ := ne_of_mem_orientation hQ (hQc trivial)
        rcases hz with hz | hz | hz
        · exact n2 hz.symm
        · exact n4 hz.symm
        · exact hout w (hz ▸ hQc trivial)
    · have hac : a.card = 3 := by
        rw [← Finset.card_image_of_injective a hg.injective, he, hs3]
      have hsub : ({d'.1.1, d'.1.2} : Finset (Fin n')) ⊆ a := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
          ← hg.injective.mem_finset_image, he, h1, h2]
        simp
      obtain ⟨r, hr⟩ := exists_triangle_of_mem_linkEdges (K := K') (x := d'.1.1)
        (e := a.erase d'.1.1) (mem_linkEdges.2 ⟨by
          rw [Finset.card_erase_of_mem (hsub (by simp)), hac], Finset.notMem_erase _ _,
          by rwa [Finset.insert_erase (hsub (by simp))]⟩)
      rw [Finset.insert_erase (hsub (by simp))] at hr
      rcases face_eq_or_face_swap_eq S' (d := d') (t := r) (hr.symm ▸ hsub) with h | h
      · exfalso
        obtain rfl : t' = r := Sum.inl_injective (hd'.symm.trans h)
        have hz : g c' ∈ ({f d.1.2, f d.1.1, z} : Finset (Fin m)) := by
          rw [← he, ← hr, hcv']
          simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        obtain ⟨-, n2, -, n4, -, -⟩ := ne_of_mem_orientation hQ (hQc' not_false)
        rcases hz with hz | hz | hz
        · exact n2 hz.symm
        · exact n4 hz.symm
        · exact hout w' (hz ▸ hQc' not_false)
      · exact ⟨r, h, hr ▸ he⟩
  refine false_of_two_leading_out hQ (hQc trivial) (hQc' not_false) hne
    (fun ⟨u, hu⟩ => hcin ⟨u, fun _ => hu, fun h => absurd trivial h⟩)
    (fun ⟨u, hu⟩ => hcin' ⟨u, fun h => absurd h not_false, fun _ => hu⟩)
    fun z z' hz ho hz' ho' => ?_
  obtain ⟨r, hr, he⟩ := hin z hz ho
  obtain ⟨r', hr', he'⟩ := hin z' hz' ho'
  obtain rfl : r = r' := Sum.inl_injective (hr.symm.trans hr')
  obtain ⟨u, hu⟩ := hz
  obtain ⟨-, -, hxz, -, hyz, -⟩ := ne_of_mem_orientation hQ hu
  have hmem : z ∈ ({f d.1.2, f d.1.1, z'} : Finset (Fin m)) := by
    rw [← he', he]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  exacts [(hxz h.symm).elim, (hyz h.symm).elim, h]

open StringNet in
/-- **Discs with one marked vertex have the same sides.** -/
theorem disc_sides_of_orientations
    (hshare : ∀ (d : K.Dart) (j : ι), S.face d = Sum.inr j →
      ∃ d' : K'.Dart, g d'.1.1 = f d.1.1 ∧ g d'.1.2 = f d.1.2)
    (hmark : ∀ j, g (v' j) = f (v j)) (j : ι) :
    (walk S.toMap (S.base.1 (Sum.inr j))).map (fun d => (f d.1.1, f d.1.2)) =
      (walk S'.toMap (S'.base.1 (Sum.inr j))).map fun d => (g d.1.1, g d.1.2) := by
  classical
  set N := S.toMap.rot⁻¹ * S.toMap.flip
  set N' := S'.toMap.rot⁻¹ * S'.toMap.flip
  -- the next side starts at the end of the last
  have hnext : ∀ d, (N d).1.1 = d.1.2 := fun d => (S.vert_eq_iff (N d) d.swap).2
    ⟨1, by rw [zpow_one]; exact S.rot.apply_symm_apply _⟩
  have hnext' : ∀ d, (N' d).1.1 = d.1.2 := fun d => (S'.vert_eq_iff (N' d) d.swap).2
    ⟨1, by rw [zpow_one]; exact S'.rot.apply_symm_apply _⟩
  have hface : ∀ d, S.face (N d) = S.face d := fun d =>
    ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]; rfl⟩).symm
  have hface' : ∀ d, S'.face (N' d) = S'.face d := fun d =>
    ((S'.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]; rfl⟩).symm
  let Same : K.Dart → K'.Dart → Prop := fun d d' => g d'.1.1 = f d.1.1 ∧ g d'.1.2 = f d.1.2
  have hinj' : ∀ {d : K.Dart} {a a' : K'.Dart}, Same d a → Same d a' → a = a' := fun ha ha' =>
    Subtype.ext (Prod.ext (hg.injective (ha.1.trans ha'.1.symm))
      (hg.injective (ha.2.trans ha'.2.symm)))
  have hinj : ∀ {d d₁ : K.Dart} {a : K'.Dart}, Same d a → Same d₁ a → d = d₁ := fun ha ha' =>
    Subtype.ext (Prod.ext (hf.injective (ha.1.symm.trans ha'.1))
      (hf.injective (ha.2.symm.trans ha'.2)))
  have hdisc : ∀ {d : K.Dart} {a : K'.Dart} {i : ι}, S.face d = Sum.inr i → Same d a →
      ∃ i', S'.face a = Sum.inr i' := fun hd ha =>
    exists_discDart_of_shared hQ S S' hf hg hfree himg himg' hcommon hsrc htgt hd ha.1 ha.2
  -- the first sides correspond
  set d₀ := S.discBase j
  have hd₀ : S.face d₀ = Sum.inr j := S.face_discBase j
  obtain ⟨a₀, ha₀⟩ := hshare d₀ j hd₀
  obtain ⟨i₀, hi₀⟩ := hdisc hd₀ ha₀
  have hbase : a₀ = S'.discBase j := by
    refine S'.disc_vertex_inj _ _ i₀ j hi₀ (S'.face_discBase j) (hg.injective ?_)
    rw [ha₀.1, S.vert_discBase, S'.vert_discBase, hmark]
  -- each further one does
  have hstep : ∀ k : ℕ, S.face ((⇑N)^[k] d₀) = Sum.inr j ∧
      Same ((⇑N)^[k] d₀) ((⇑N')^[k] (S'.discBase j)) := by
    intro k
    induction k with
    | zero => exact ⟨hd₀, hbase ▸ ha₀⟩
    | succ k ih =>
      obtain ⟨hk, hs⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hk' : S.face (N ((⇑N)^[k] d₀)) = Sum.inr j := (hface _).trans hk
      refine ⟨hk', ?_⟩
      obtain ⟨a, ha⟩ := hshare _ j hk'
      obtain ⟨i, hi⟩ := hdisc hk' ha
      obtain ⟨i', hi'⟩ := hdisc hk hs
      convert ha using 1
      refine S'.disc_vertex_inj _ _ i' i ((hface' _).trans hi') hi ?_
      exact hg.injective (by rw [hnext', ha.1, hnext, hs.2])
  have hper : Function.minimalPeriod (⇑N) d₀ = Function.minimalPeriod (⇑N') (S'.discBase j) :=
    Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => by
      constructor <;> intro hk
      · refine hinj' (hstep k).2 ?_
        rw [show (⇑N)^[k] d₀ = d₀ from hk]
        exact (hstep 0).2
      · refine hinj (hstep k).2 ?_
        rw [show (⇑N')^[k] (S'.discBase j) = S'.discBase j from hk]
        exact (hstep 0).2
  show (List.iterate (⇑N) d₀ _).map _ = (List.iterate (⇑N') (S'.discBase j) _).map _
  refine List.ext_getElem (by simp only [List.length_map, List.length_iterate]; exact hper)
    fun k h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_iterate]
  exact Prod.ext (hstep k).2.1.symm (hstep k).2.2.symm

end ShortProofs.TuraevViroExtended
