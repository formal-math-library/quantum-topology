/-
Every word presents its surface.
-/
import Canon.Lemmas.Links3.Proofs.Surface.CornerOrder
import Canon.Lemmas.Links3.Proofs.Surface.PolygonSchemes

/-!
# The presentation of the surface of a word

The disc maps onto the official surface of a polygon (`Published3.PolygonScheme.Surface`). This map
is a presentation in the sense of the proofs (`Manifold3.SeifertIsotopy.PolygonGluing`), with the
given word.

## Main results

* `Published3.Links.PolygonSchemes.exists_polygonGluing`
-/

noncomputable section

open Manifold3.SeifertIsotopy Metric Set

namespace Published3.Links.PolygonSchemes

variable {A : Type*} [DecidableEq A] (Q : PolygonScheme A)

/-- Every side has a partner. -/
theorem exists_partner (k : Fin Q.word.length) : ∃ p ≠ k,
    ∀ l, (Q.word.get k).1 = (Q.word.get l).1 ↔ l = k ∨ l = p := by
  have h := Q.count_letter _ (List.get_mem Q.word k)
  set s := Finset.univ.filter fun l => (Q.word.get k).1 = (Q.word.get l).1 with hs
  have h0 : ∀ a : A, (Finset.univ.filter fun l => a = (Q.word.get l).1).card =
      (Q.word.map Prod.fst).count a := fun a => by
    conv_rhs => rw [← List.ofFn_get Q.word, List.map_ofFn]
    rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
    rfl
  have h1 : s.card = 2 := (h0 _).trans h
  have hk : k ∈ s := by simp [hs]
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 ((Finset.card_erase_of_mem hk).trans (by rw [h1]))
  have h2 : ∀ j, j ∈ s ↔ j = k ∨ j = l := fun j => by
    rw [← Finset.insert_erase hk, hl]
    simp
  have h3 : l ∈ s.erase k := hl ▸ Finset.mem_singleton_self l
  exact ⟨l, (Finset.mem_erase.1 h3).1, fun j => by rw [← h2]; simp [hs]⟩

/-- The sides that a word glues. -/
theorem exists_glues : ∃ (p : ℕ → ℕ) (r : ℕ → Bool), Glues Q Q.word.length p r ∧
    ∀ k < Q.word.length, p k < Q.word.length ∧ p k ≠ k ∧ p (p k) = k ∧ r (p k) = r k := by
  choose q hne hq using exists_partner Q
  have hqq : ∀ k, q (q k) = k := fun k =>
    (((hq _ k).1 ((hq k _).2 (.inr rfl)).symm).resolve_left (hne k).symm).symm
  let p : ℕ → ℕ := fun k => if h : k < Q.word.length then q ⟨k, h⟩ else 0
  let r : ℕ → Bool := fun k => if h : k < Q.word.length then
    (Q.word.get ⟨k, h⟩).2 ^^ (Q.word.get (q ⟨k, h⟩)).2 else false
  have hp : ∀ k : Fin Q.word.length, p k = q k := fun k => dif_pos k.2
  have hr : ∀ k : Fin Q.word.length, r k = ((Q.word.get k).2 ^^ (Q.word.get (q k)).2) :=
    fun k => dif_pos k.2
  refine ⟨p, r, ⟨rfl, fun k l x y hx hy => ?_, fun k x y hx hy => ?_⟩, fun k hk => ?_⟩
  · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    rw [hp ⟨k, hk⟩]
    simpa only [Fin.ext_iff, List.get_eq_getElem] using hq ⟨k, hk⟩ ⟨l, hl⟩
  · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    rw [hr ⟨k, hk⟩]
    simp only [hp ⟨k, hk⟩, List.get_eq_getElem]
  · lift k to Fin Q.word.length using hk
    rw [hp, hp, hqq, hr, hr, hqq, Bool.xor_comm]
    exact ⟨(q k).2, fun h => hne k (Fin.ext h), rfl, rfl⟩

/-- A function on the disc may be given by its values on the sides. -/
theorem exists_code {n : ℕ} (hn : 0 < n) {T : Type*} (f : ℕ → ℝ → T) :
    ∃ c : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 ⊕ T,
      (∀ v : closedBall (0 : ℂ) 1, ‖(v : ℂ)‖ < 1 → ∀ w, c v = c w → v = w) ∧
      ∀ k < n, ∀ s ∈ Ico (0 : ℝ) 1, c (rimPoint n (k + s)) = .inr (f k s) := by
  have h : ∀ v : closedBall (0 : ℂ) 1, ‖(v : ℂ)‖ = 1 →
      ∃ k < n, ∃ s ∈ Ico (0 : ℝ) 1, rimPoint n (k + s) = v := fun v hv => by
    obtain ⟨k, hk, s, hs, e⟩ := exists_rim_eq hn ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
    exact ⟨k, hk, s, hs, Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) e)⟩
  choose K hK S hS hKS using h
  refine ⟨fun v => if hv : ‖(v : ℂ)‖ = 1 then .inr (f (K v hv) (S v hv)) else .inl v,
    fun v hv w h => ?_, fun k hk s hs => ?_⟩
  · beta_reduce at h
    rw [dif_neg hv.ne] at h
    split_ifs at h
    exact Sum.inl_injective h
  have h1 : ‖(rimPoint n (k + s) : ℂ)‖ = 1 := Circle.norm_coe _
  obtain ⟨h2, h3⟩ := eq_of_rim_eq (hK _ h1) hk (hS _ h1) hs
    (Subtype.ext (congrArg (fun v : closedBall (0 : ℂ) 1 => (v : ℂ)) (hKS _ h1)))
  exact (dif_pos h1).trans (by rw [h2, h3])

/-- The corners of a polygon in cyclic order round the vertices. -/
theorem exists_places {n : ℕ} {p : ℕ → ℕ} {r : ℕ → Bool}
    (hp : ∀ k < n, p k < n ∧ p k ≠ k ∧ p (p k) = k ∧ r (p k) = r k) :
    ∃ (cls deg place : ℕ → ℕ) (mirror : ℕ → Bool), (∀ k < n, place k < deg (cls k)) ∧
      (∀ k < n, ∀ l < n, cls k = cls l → place k = place l → k = l) ∧
      (∀ k < n, ∀ j < deg (cls k), ∃ l < n, cls l = cls k ∧ place l = j) ∧
      (∀ k < n, ∀ e : Bool, cls (sideCorner n k e) = cls (sideCorner n (p k) (e ^^ r k)) ∧
        (place (sideCorner n k e) + ((!e) ^^ mirror (sideCorner n k e)).toNat) %
            deg (cls (sideCorner n k e)) =
          (place (sideCorner n (p k) (e ^^ r k)) +
              ((!(e ^^ r k)) ^^ mirror (sideCorner n (p k) (e ^^ r k))).toNat) %
            deg (cls (sideCorner n (p k) (e ^^ r k)))) ∧
      ∀ R : ℕ → ℕ → Prop, Equivalence R →
        (∀ k < n, ∀ e : Bool, R (sideCorner n k e) (sideCorner n (p k) (e ^^ r k))) →
        ∀ k < n, ∀ l < n, cls k = cls l → R k l := by
  let a : Fin n × Bool → Fin n × Bool := fun x =>
    (⟨sideCorner n (p (cornerSide n x.1 x.2)) (x.2 ^^ r (cornerSide n x.1 x.2)),
      sideCorner_lt (hp _ (cornerSide_lt x.1.2 _)).1 _⟩, x.2 ^^ r (cornerSide n x.1 x.2))
  have ha : ∀ k (hk : k < n) (e : Bool), a (⟨sideCorner n k e, sideCorner_lt hk e⟩, e) =
      (⟨sideCorner n (p k) (e ^^ r k), sideCorner_lt (hp k hk).1 _⟩, e ^^ r k) := fun k hk e => by
    simp only [a, cornerSide_sideCorner hk]
  have hx : ∀ x : Fin n × Bool, ∃ k, ∃ hk : k < n,
      x = (⟨sideCorner n k x.2, sideCorner_lt hk x.2⟩, x.2) := fun x =>
    ⟨cornerSide n x.1 x.2, cornerSide_lt x.1.2 _,
      Prod.ext (Fin.ext (sideCorner_cornerSide x.1.2 _).symm) rfl⟩
  have hinv : Function.Involutive a := fun x => by
    obtain ⟨k, hk, h⟩ := hx x
    obtain ⟨h1, -, h2, h3⟩ := hp k hk
    rw [h, ha k hk, ha (p k) h1]
    simp only [h2, h3, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hne : ∀ x, a x ≠ x := fun x h' => by
    obtain ⟨k, hk, h⟩ := hx x
    obtain ⟨h1, h2, -, -⟩ := hp k hk
    rw [h, ha k hk, Prod.mk.injEq, Fin.mk.injEq] at h'
    obtain ⟨h3, h4⟩ := h'
    rw [h4] at h3
    exact h2 ((cornerSide_sideCorner h1 x.2).symm.trans (h3 ▸ cornerSide_sideCorner hk x.2))
  obtain ⟨cls, deg, place, mirror, h1, h2, h3, h4, h5⟩ := exists_cornerOrder hinv hne
  let cls' : ℕ → ℕ := fun k => if h : k < n then Encodable.encode (cls ⟨k, h⟩) else 0
  let deg' : ℕ → ℕ := fun m => (Encodable.decode (α := Fin n × Bool) m).elim 0 deg
  let place' : ℕ → ℕ := fun k => if h : k < n then place ⟨k, h⟩ else 0
  let mirror' : ℕ → Bool := fun k => if h : k < n then mirror ⟨k, h⟩ else false
  have hc : ∀ {k} (hk : k < n), cls' k = Encodable.encode (cls ⟨k, hk⟩) := fun hk => dif_pos hk
  have hd : ∀ x, deg' (Encodable.encode x) = deg x := fun x => by simp only [deg',
    Encodable.encodek, Option.elim_some]
  have hl : ∀ {k} (hk : k < n), place' k = place ⟨k, hk⟩ := fun hk => dif_pos hk
  have hm : ∀ {k} (hk : k < n), mirror' k = mirror ⟨k, hk⟩ := fun hk => dif_pos hk
  refine ⟨cls', deg', place', mirror', fun k hk => ?_, fun k hk l hl' h h' => ?_,
    fun k hk j hj => ?_, fun k hk e => ?_, fun R hR h k hk l hl' hkl => ?_⟩
  · rw [hc hk, hd, hl hk]
    exact h1 _
  · rw [hc hk, hc hl'] at h
    rw [hl hk, hl hl'] at h'
    exact congrArg Fin.val (h2 _ _ (Encodable.encode_injective h) h')
  · rw [hc hk, hd] at hj
    obtain ⟨d, hd1, hd2⟩ := h3 _ j hj
    exact ⟨d, d.2, by rw [hc hk, hc d.2, hd1], by rw [hl d.2, hd2]⟩
  · have h := h4 (⟨sideCorner n k e, sideCorner_lt hk e⟩, e)
    rw [ha k hk] at h
    have hs := sideCorner_lt hk e
    have hs' := sideCorner_lt (hp k hk).1 (e ^^ r k)
    rw [hc hs, hc hs', hd, hd, hl hs, hl hs', hm hs, hm hs']
    exact ⟨congrArg _ h.1, h.2⟩
  · rw [hc hk, hc hl'] at hkl
    refine h5 (fun c d => R c d) ⟨fun _ => hR.refl _, hR.symm, hR.trans⟩ (fun x => ?_) _ _
      (Encodable.encode_injective hkl)
    obtain ⟨k, hk, hx⟩ := hx x
    rw [hx, ha k hk]
    exact h k hk _

/-- **Every word presents its surface.**  The map of the disc onto the official surface of a word
with at least one letter is a presentation by a polygon with paired sides, and its word is the given
one. -/
theorem exists_polygonGluing (hQ : Q.word ≠ []) : ∃ P : PolygonGluing Q.word.length
    fun v => (Quot.mk Q.Glued (discClamp v) : Q.Surface), IsWordOf P Q := by
  set n := Q.word.length with hn
  have hn0 : 0 < n := List.length_pos_iff.2 hQ
  obtain ⟨p, r, hg, hp⟩ := exists_glues Q
  obtain ⟨cls, deg, place, mirror, h1, h2, h3, h4, h5⟩ := exists_places hp
  obtain ⟨c, hc0, hc⟩ := exists_code hn0 fun k s =>
    if s = 0 then Sum.inl (cls k) else Sum.inr s((k, s), (p k, flipParam (r k) s))
  have hc' : ∀ k < n, c (rimPoint n k) = .inr (.inl (cls k)) := fun k hk => by
    rw [← add_zero (k : ℝ), hc k hk 0 ⟨le_rfl, one_pos⟩, if_pos rfl]
  have hcs : ∀ k < n, ∀ s ∈ Ioo (0 : ℝ) 1, c (rimPoint n (k + s)) =
      .inr (.inr s((k, s), (p k, flipParam (r k) s))) := fun k hk s hs => by
    rw [hc k hk s ⟨hs.1.le, hs.2⟩, if_neg hs.1.ne']
  have hcg : ∀ {v w}, Q.Glued v w → c v = c w := hg.apply_eq fun k hk s hs => by
    obtain ⟨hl, -, hpp, hrp⟩ := hp k hk
    have he : ∀ e : Bool, c (rimPoint n (k + e.toNat)) =
        c (rimPoint n (p k + flipParam (r k) e.toNat)) := fun e => by
      rw [← rimPoint_sideCorner hk, rimPoint_flipParam hl, hc' _ (sideCorner_lt hk e),
        hc' _ (sideCorner_lt hl _), (h4 k hk e).1]
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using he false
    rcases hs.2.eq_or_lt with rfl | hs1
    · simpa using he true
    have hff : flipParam (r k) (flipParam (r k) s) = s := by cases r k <;> simp [flipParam]
    rw [hcs k hk s ⟨hs0, hs1⟩, hcs _ hl _ (flipParam_mem ⟨hs0, hs1⟩ _), hpp, hrp, hff,
      Sym2.eq_swap]
  have hcq : ∀ {v w}, (Quot.mk Q.Glued v : Q.Surface) = Quot.mk Q.Glued w → c v = c w :=
    congrArg (Quot.lift c fun _ _ => hcg)
  have hF : ∀ t, (Quot.mk Q.Glued (discClamp (rim n t)) : Q.Surface) = rimClass Q t :=
    fun t => congrArg (Quot.mk Q.Glued) (discClamp_rim n t)
  refine ⟨{
    pos := hn0
    continuous := continuous_quot_mk.comp continuous_discClamp
    exists_apply_eq := fun x => ?_
    apply_eq_of_norm_lt := fun v w hv hw h => ?_
    partner := p
    rev := r
    partner_lt := fun k hk => (hp k hk).1
    partner_ne := fun k hk => (hp k hk).2.1
    partner_partner := fun k hk => (hp k hk).2.2.1
    rev_partner := fun k hk => (hp k hk).2.2.2
    side_eq_iff := fun k hk l hl s hs u hu => ?_
    side_ne_vertex := fun k hk l hl s hs h => ?_
    cls := cls
    deg := deg
    place := place
    mirror := mirror
    vertex_eq_iff := fun k hk l hl => ?_
    place_lt := h1
    place_injective := h2
    exists_place := h3
    ray_eq := h4 }, hg⟩
  · obtain ⟨v, rfl⟩ := Quot.exists_rep x
    have hv := mem_closedBall_zero_iff.1 v.2
    exact ⟨v, hv, by rw [discClamp_of_le hv]⟩
  · rw [discClamp_of_le hv.le, discClamp_of_le hw] at h
    exact congrArg Subtype.val (hc0 _ hv _ (hcq h))
  · rw [hF, hF]
    refine ⟨fun h => ?_, ?_⟩
    · have h := hcq h
      rw [hcs k hk s hs, hcs l hl u hu, Sum.inr.injEq, Sum.inr.injEq, Sym2.eq_iff, Prod.mk.injEq,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      exact h.imp (fun h => ⟨h.1.1.symm, h.1.2.symm⟩) fun h => ⟨h.2.1.symm, h.2.2.symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [rfl, hg.rimClass_side hk hl (Ioo_subset_Icc_self hs)]
  · rw [hF, hF] at h
    have h := hcq h
    rw [hcs k hk s hs, hc' l hl] at h
    simp at h
  · rw [hF, hF]
    refine ⟨fun h => ?_, fun h => h5 (fun k l => rimClass Q k = rimClass Q l)
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun k hk => hg.rimClass_sideCorner hk (hp k hk).1)
      k hk l hl h⟩
    have h := hcq h
    rw [hc' k hk, hc' l hl] at h
    simpa using h

end Published3.Links.PolygonSchemes
