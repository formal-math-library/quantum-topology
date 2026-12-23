/-
A triangulated surface with discs split along a set of its components.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Mathlib.Data.Finset.Sort

/-!
# Parts of a triangulated surface closed by discs

A set of vertices that contains every simplex it meets is a union of components.  It cuts out a
part of a surface closed by discs, with the vertices in their order, and two complementary sets
split the surface as a disjoint union.

## Main results

* `ShortProofs.TuraevViro.exists_isPart`: the part over a union of components.
* `ShortProofs.TuraevViro.exists_isDisjointUnion`: a set of components and its complement.
-/

noncomputable section

namespace ShortProofs.TuraevViro

open PreAbstractSimplicialComplex Function
open _root_.TuraevViro

variable {n n₁ : ℕ} {ι ι₁ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}

/-- The subcomplex of `K` on the vertices numbered by `i`. -/
def vertexComplex (K : PreAbstractSimplicialComplex (Fin n)) (i : Fin n₁ → Fin n) :
    PreAbstractSimplicialComplex (Fin n₁) where
  faces := {s | s.image i ∈ K.faces}
  isRelLowerSet_faces := fun _ hs => ⟨Finset.image_nonempty.1 (K.isRelLowerSet_faces hs).1,
    fun _ hts ht => mem_faces_of_subset hs (Finset.image_subset_image hts) (ht.image i)⟩

open Classical in
/-- **The part over a union of components.** -/
theorem exists_isPart (S : DiscClosure K P v) {i : Fin n₁ → Fin n} (hi : StrictMono i)
    (hclosed : ∀ s ∈ K.faces, ∀ x ∈ s, x ∈ Set.range i → ∀ y ∈ s, y ∈ Set.range i)
    {j : ι₁ → ι} (hj : Injective j) (hrange : ∀ a, a ∈ Set.range j ↔ v a ∈ Set.range i)
    {v₁ : ι₁ → Fin n₁} (hv : ∀ a, i (v₁ a) = v (j a)) :
    ∃ S₁ : DiscClosure (vertexComplex K i) {p | i ∘ p ∈ P} v₁, IsPart S S₁ i j := by
  set K₁ := vertexComplex K i
  set P₁ : Set (Fin 3 → Fin n₁) := {p | i ∘ p ∈ P}
  have hmem : ∀ s ∈ K₁.faces, s.image i ∈ K.faces := fun _ hs => hs
  let U : Set (Fin n) := Set.range i
  let md : K₁.Dart → {d : K.Dart // d.1.1 ∈ U} := fun d =>
    ⟨⟨(i d.1.1, i d.1.2), fun e => d.2.1 (hi.injective e), by simpa using hmem _ d.2.2⟩,
      d.1.1, rfl⟩
  have hswap : ∀ d : K.Dart, d.1.1 ∈ U → d.1.2 ∈ U := fun d hd =>
    hclosed _ d.2.2 _ (Finset.mem_insert_self _ _) hd _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hmd : Bijective md := by
    refine ⟨fun a b h => ?_, fun ⟨⟨⟨a, b⟩, hab, hf⟩, ha⟩ => ?_⟩
    · exact Subtype.ext (Prod.ext (hi.injective (congrArg (fun z => z.1.1.1) h))
        (hi.injective (congrArg (fun z => z.1.1.2) h)))
    · obtain ⟨y, hy⟩ := hswap ⟨(a, b), hab, hf⟩ ha
      obtain ⟨x, hx⟩ := id ha
      refine ⟨⟨(x, y), fun e => hab (hx.symm.trans ((congrArg i e).trans hy)), ?_⟩,
        Subtype.ext (Subtype.ext (Prod.ext hx hy))⟩
      show ({x, y} : Finset _).image i ∈ K.faces
      simp only [Finset.image_insert, Finset.image_singleton, hx]
      exact hy.symm ▸ hf
  let eD : K₁.Dart ≃ {d : K.Dart // d.1.1 ∈ U} := Equiv.ofBijective md hmd
  let mt : K₁.OrdTriangle → K.OrdTriangle := RelativeComplex.mapTriangle i hi hmem
  have hmt : ∀ {t : K.OrdTriangle}, t.1.1 ∈ U → ∃ t', mt t' = t := by
    intro t ht
    have h := fun y (hy : y ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n))) =>
      hclosed _ t.2.2.2 _ (Finset.mem_insert_self _ _) ht y hy
    obtain ⟨x, hx⟩ := ht
    obtain ⟨y, hy⟩ := h t.1.2.1 (by simp)
    obtain ⟨z, hz⟩ := h t.1.2.2 (by simp)
    refine RelativeComplex.exists_mapTriangle_eq i hi hmem t (s := {x, y, z}) ?_ ?_
    · show ({x, y, z} : Finset _).image i ∈ K.faces
      simpa [hx, hy, hz] using t.2.2.2
    · simp [hx, hy, hz]
  have hside : ∀ (t : K₁.OrdTriangle) (b : Bool) (a : Fin 3),
      (eD (t.side b a)).1 = (mt t).side b a := fun t b a => by
    cases b <;> fin_cases a <;> rfl
  have hor : ∀ t : K₁.OrdTriangle,
      ![(mt t).1.1, (mt t).1.2.1, (mt t).1.2.2] ∈ P ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁ := fun t => by
    have : i ∘ ![t.1.1, t.1.2.1, t.1.2.2] = ![i t.1.1, i t.1.2.1, i t.1.2.2] := by
      funext a; fin_cases a <;> rfl
    show _ ↔ i ∘ _ ∈ P
    rw [this]
    rfl
  have hrot₁ : ∀ d : K.Dart, (S.rot d).1.1 = d.1.1 := fun d =>
    ((S.vert_eq_iff d (S.rot d)).2 ⟨1, by simp⟩).symm
  let rotU : Equiv.Perm {d : K.Dart // d.1.1 ∈ U} := S.rot.subtypePerm fun d => by rw [hrot₁]
  let rot₁ : Equiv.Perm K₁.Dart := eD.symm.permCongr rotU
  have hstep : ∀ d : K.Dart, d.1.1 ∈ U → ((S.rot⁻¹ * Dart.flip K) d).1.1 ∈ U := fun d hd => by
    have h := hrot₁ ((S.rot⁻¹ * Dart.flip K) d)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ← h]
    exact hswap d hd
  let φ : K₁.Dart → K.Dart := fun d => (eD d).1
  have hφ : Injective φ := Subtype.val_injective.comp eD.injective
  have hφrot : ∀ d, φ (rot₁ d) = S.rot (φ d) := fun d => by
    show (eD (eD.symm.permCongr rotU d)).1 = _
    simp [Equiv.permCongr_apply, rotU]
    rfl
  have hφwalk : ∀ d, φ ((rot₁⁻¹ * Dart.flip K₁) d) = (S.rot⁻¹ * Dart.flip K) (φ d) := fun d => by
    refine Equiv.Perm.eq_inv_iff_eq.2 ((hφrot _).symm.trans ?_)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rfl
  have hcyc : ∀ {σ : Equiv.Perm K.Dart} {τ : Equiv.Perm K₁.Dart},
      (∀ d, φ (τ d) = σ (φ d)) → ∀ d d', σ.SameCycle (φ d) (φ d') ↔ τ.SameCycle d d' := by
    intro σ τ h d d'
    have hp : ∀ (m : ℕ) d, φ ((τ ^ m) d) = (σ ^ m) (φ d) := fun m => by
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih => exact fun d => by rw [pow_succ', pow_succ', Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply, h, ih]
    constructor
    · intro e
      obtain ⟨m, hm⟩ := e.exists_nat_pow_eq
      exact ⟨m, hφ (by rw [zpow_natCast, hp, hm])⟩
    · intro e
      obtain ⟨m, hm⟩ := e.exists_nat_pow_eq
      exact ⟨m, by rw [zpow_natCast, ← hp, hm]⟩
  have hface : ∀ d : K₁.Dart, ∃ f : K₁.OrdTriangle ⊕ ι₁,
      Sum.map mt j f = S.face (φ d) := fun d => by
    rcases hf : S.face (φ d) with t | a
    · have hc : (S.rot⁻¹ * Dart.flip K).SameCycle (φ d)
          (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 0) :=
        (S.face_eq_iff _ _).1 (hf.trans (S.face_side t).symm)
      obtain ⟨m, hm⟩ := hc.exists_nat_pow_eq
      have hin : ∀ l : ℕ, (((S.rot⁻¹ * Dart.flip K) ^ l) (φ d)).1.1 ∈ U := fun l => by
        induction l with
        | zero => exact (eD d).2
        | succ l ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hstep _ ih
      have hu := hin m
      rw [hm] at hu
      obtain ⟨t', rfl⟩ : ∃ t', mt t' = t := hmt (by
        rcases Bool.eq_false_or_eq_true (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) with hb | hb <;>
          rw [hb] at hu
        · exact hu
        · exact hclosed _ t.2.2.2 t.1.2.2 (by simp) hu _ (by simp))
      exact ⟨Sum.inl t', rfl⟩
    · have hc : (S.rot⁻¹ * Dart.flip K).SameCycle (φ d) (S.discBase a) :=
        (S.face_eq_iff _ _).1 (hf.trans (S.face_discBase a).symm)
      obtain ⟨m, hm⟩ := hc.exists_nat_pow_eq
      have hin : ∀ l : ℕ, (((S.rot⁻¹ * Dart.flip K) ^ l) (φ d)).1.1 ∈ U := fun l => by
        induction l with
        | zero => exact (eD d).2
        | succ l ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hstep _ ih
      have hu := hin m
      rw [hm, S.vert_discBase] at hu
      obtain ⟨a', rfl⟩ := (hrange a).2 hu
      exact ⟨Sum.inr a', rfl⟩
  choose face₁ hface₁ using hface
  have hinj : Injective (Sum.map mt j) :=
    (RelativeComplex.mapTriangle_injective i hi hmem).sumMap hj
  have hbase : ∀ a : ι₁, (S.discBase (j a)).1.1 ∈ U := fun a => by
    rw [S.vert_discBase]
    exact ⟨v₁ a, hv a⟩
  let base₁ : ι₁ → K₁.Dart := fun a => eD.symm ⟨S.discBase (j a), hbase a⟩
  have hφbase : ∀ a, φ (base₁ a) = S.discBase (j a) := fun a => by
    simp only [φ, base₁, eD.apply_symm_apply]
  have hsideφ : ∀ (t : K₁.OrdTriangle) (a : Fin 3),
      φ (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁)) a) =
        (mt t).side (decide (![(mt t).1.1, (mt t).1.2.1, (mt t).1.2.2] ∈ P)) a := fun t a => by
    rw [show φ _ = _ from hside t _ a, decide_eq_decide.2 (hor t)]
  let S₁ : DiscClosure K₁ P₁ v₁ :=
    { rot := rot₁
      face := face₁
      discBase := base₁
      vert_surjective := fun x => by
        obtain ⟨d, hd⟩ := S.vert_surjective (i x)
        refine ⟨eD.symm ⟨d, x, hd.symm⟩, hi.injective ?_⟩
        exact (congrArg (fun z : {d : K.Dart // d.1.1 ∈ U} => z.1.1.1)
          (eD.apply_symm_apply ⟨d, x, hd.symm⟩)).trans hd
      card_le_three := fun s hs =>
        (Finset.card_image_of_injective s hi.injective).symm.trans_le
          (S.card_le_three _ (hmem s hs))
      vert_eq_iff := fun d d' =>
        (hi.injective.eq_iff.symm.trans (S.vert_eq_iff (φ d) (φ d'))).trans (hcyc hφrot d d')
      face_eq_iff := fun d d' => by
        rw [← hinj.eq_iff, hface₁, hface₁, S.face_eq_iff, hcyc hφwalk]
      face_side := fun t => hinj <| by
        rw [hface₁, hsideφ]
        exact S.face_side (mt t)
      next_side := fun t a => hφ <| by
        rw [hφwalk, hsideφ, hsideφ]
        exact S.next_side (mt t) a
      face_discBase := fun a => hinj <| by
        rw [hface₁, hφbase]
        exact S.face_discBase (j a)
      vert_discBase := fun a => hi.injective <| by
        refine (congrArg (fun z : K.Dart => z.1.1) (hφbase a)).trans ?_
        rw [S.vert_discBase, hv]
      disc_vertex_inj := fun d d' a a' h h' e => hφ <|
        S.disc_vertex_inj (φ d) (φ d') (j a) (j a') (by rw [← hface₁, h]; rfl)
          (by rw [← hface₁, h']; rfl) (congrArg i e)
      disc_opposite := fun d a h => by
        obtain ⟨t, ht⟩ := S.disc_opposite (φ d) (j a) (by rw [← hface₁, h]; rfl)
        rw [show (φ d).swap = φ d.swap from rfl, ← hface₁] at ht
        rcases hf : face₁ d.swap with t' | a' <;> rw [hf] at ht
        exacts [⟨t', rfl⟩, absurd ht Sum.inr_ne_inl] }
  refine ⟨S₁, hi, hmem, hor, fun d d' hd => ?_, fun a => (congrArg Subtype.val (hφbase a)).symm⟩
  obtain rfl : φ d = d' := Subtype.ext hd.symm
  exact (congrArg Subtype.val (hφrot d)).symm

/-- **A set of components and its complement** split the surface. -/
theorem exists_isDisjointUnion {ι₂ : Type} (S : DiscClosure K P v) (U : Finset (Fin n))
    (hU : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, (x ∈ U ↔ y ∈ U))
    {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} (hj : Bijective (Sum.elim j₁ j₂))
    (h₁ : ∀ a, v (j₁ a) ∈ U) (h₂ : ∀ a, v (j₂ a) ∉ U) :
    ∃ (n₁ n₂ : ℕ) (i₁ : Fin n₁ → Fin n) (i₂ : Fin n₂ → Fin n) (v₁ : ι₁ → Fin n₁)
      (v₂ : ι₂ → Fin n₂) (K₁ : PreAbstractSimplicialComplex (Fin n₁))
      (K₂ : PreAbstractSimplicialComplex (Fin n₂)) (P₁ : Set (Fin 3 → Fin n₁))
      (P₂ : Set (Fin 3 → Fin n₂)) (S₁ : DiscClosure K₁ P₁ v₁) (S₂ : DiscClosure K₂ P₂ v₂),
      IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂ ∧ Set.range i₁ = U ∧ Set.range i₂ = (↑U : Set (Fin n))ᶜ ∧
        (∀ a, i₁ (v₁ a) = v (j₁ a)) ∧ ∀ a, i₂ (v₂ a) = v (j₂ a) := by
  classical
  let i₁ : Fin U.card → Fin n := U.orderEmbOfFin rfl
  let i₂ : Fin Uᶜ.card → Fin n := Uᶜ.orderEmbOfFin rfl
  have hr₁ : Set.range i₁ = ↑U := U.range_orderEmbOfFin rfl
  have hr₂ : Set.range i₂ = ↑(Uᶜ) := Uᶜ.range_orderEmbOfFin rfl
  have m₁ : ∀ x, x ∈ Set.range i₁ ↔ x ∈ U := fun x => by rw [hr₁]; rfl
  have m₂ : ∀ x, x ∈ Set.range i₂ ↔ x ∉ U := fun x => by rw [hr₂]; simp
  choose v₁ hv₁ using fun a => (m₁ _).2 (h₁ a)
  choose v₂ hv₂ using fun a => (m₂ _).2 (h₂ a)
  have hsur : ∀ a, (∃ b, j₁ b = a) ∨ ∃ b, j₂ b = a := fun a => by
    obtain ⟨b | b, rfl⟩ := hj.2 a
    exacts [Or.inl ⟨b, rfl⟩, Or.inr ⟨b, rfl⟩]
  obtain ⟨S₁, hS₁⟩ := exists_isPart S (U.orderEmbOfFin rfl).strictMono
    (fun s hs x hx hxr y hy => (m₁ y).2 ((hU s hs x hx y hy).1 ((m₁ x).1 hxr)))
    (fun a b e => Sum.inl_injective (hj.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b) e))
    (fun a => ⟨by rintro ⟨b, rfl⟩; exact (m₁ _).2 (h₁ b), fun ha => by
      rcases hsur a with hb | ⟨b, rfl⟩
      exacts [hb, absurd ((m₁ _).1 ha) (h₂ b)]⟩) hv₁
  obtain ⟨S₂, hS₂⟩ := exists_isPart S (Uᶜ.orderEmbOfFin rfl).strictMono
    (fun s hs x hx hxr y hy => (m₂ y).2 fun h => (m₂ x).1 hxr ((hU s hs x hx y hy).2 h))
    (fun a b e => Sum.inr_injective (hj.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b) e))
    (fun a => ⟨by rintro ⟨b, rfl⟩; exact (m₂ _).2 (h₂ b), fun ha => by
      rcases hsur a with ⟨b, rfl⟩ | hb
      exacts [absurd (h₁ b) ((m₂ _).1 ha), hb]⟩) hv₂
  refine ⟨_, _, i₁, i₂, v₁, v₂, _, _, _, _, S₁, S₂, ⟨hS₁, hS₂, fun x y e => ?_, fun s hs => ?_,
    hj⟩, hr₁, hr₂.trans (Finset.coe_compl U), hv₁, hv₂⟩
  · exact (m₂ _).1 ⟨y, e.symm⟩ ((m₁ _).1 ⟨x, rfl⟩)
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hs).1
  have key : ∀ {m : ℕ} (i : Fin m → Fin n), (∀ y ∈ s, y ∈ Set.range i) →
      ∃ a ∈ (vertexComplex K i).faces, a.image i = s := fun i h => by
    have he : (Finset.univ.filter fun a => i a ∈ s).image i = s := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hy => (h y hy).imp fun a e => ⟨(congrArg (· ∈ s) e).mpr hy, e⟩⟩
    exact ⟨_, (congrArg (· ∈ K.faces) he).mpr hs, he⟩
  by_cases hxU : x ∈ U
  · exact Or.inl (key i₁ fun y hy => (m₁ y).2 ((hU s hs x hx y hy).1 hxU))
  · exact Or.inr (key i₂ fun y hy => (m₂ y).2 fun h => hxU ((hU s hs x hx y hy).2 h))

end ShortProofs.TuraevViro

end
