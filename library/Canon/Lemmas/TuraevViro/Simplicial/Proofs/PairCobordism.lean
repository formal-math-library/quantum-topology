/-
Oriented complexes with two closed surfaces as boundary are triangulated cobordisms.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Orientation
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.GluedBoundary
import Canon.Lemmas.SimplicialComplex.ConeCompletion
import Canon.Lemmas.SimplicialComplex.OnFinsuppOrientation
import Canon.TuraevViro.Extended.RelativeComplex
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Fans

/-!
# Oriented complexes with two closed surfaces as boundary

A triangulated cobordism between closed surfaces is an oriented complex that looks like a manifold
with boundary (`TuraevViro.RelativeComplex.isManifoldPair`).  Here is the converse: when the
boundary of an oriented combinatorial 3-manifold is the disjoint union of two closed surfaces, the
orientation of the tetrahedra orients the surfaces, and the complex is a cobordism between them.

## Main definitions

* `TuraevViro.boundaryOrderings`: the positive orderings of the triangles on the boundary.

## Main results

* `TuraevViro.isCoherent_boundaryOrderings`: a closed surface on the boundary is oriented by them.
* `TuraevViro.exists_relativeComplex`: the complex is a triangulated cobordism.
-/

open PreAbstractSimplicialComplex TuraevViro.Surfaces
open Geometry.SimplicialComplex (image_univ_fin_three)
open Published2.Links.TriangleSurface (image_univ_fin_four)

namespace TuraevViro

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- The positive orderings of the triangles of a surface `K` on the boundary of an oriented complex:
those that are positive when the fourth vertex of the tetrahedron comes last. -/
def boundaryOrderings (K : PreAbstractSimplicialComplex (Fin n)) (f : Fin n → V)
    (Q : Set (Fin 4 → V)) : Set (Fin 3 → Fin n) :=
  {t | Finset.univ.image t ∈ K.faces ∧ ∃ w, ![f (t 0), f (t 1), f (t 2), w] ∈ Q}

variable {L B : PreAbstractSimplicialComplex V} {g : V} {Q : Set (Fin 4 → V)}
  {K : PreAbstractSimplicialComplex (Fin n)} {f : Fin n → V}
  (h : IsManifoldPair L B) (hg : {g} ∉ L.faces) (hQ : L.IsOrientation Q)
  (hf : Function.Injective f) (hK : K.map f ≤ B)

include h hg hf hK in
/-- The list of the vertices of a cone over a triangle of the surface. -/
theorem injective_cone {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : {a, b, c} ∈ K.faces) : Function.Injective ![f a, f b, f c, g] ∧
      Finset.univ.image ![f a, f b, f c, g] = insert g {f a, f b, f c} ∧
      g ∉ ({f a, f b, f c} : Finset V) ∧ {f a, f b, f c} ∈ B.faces := by
  have hB : ({f a, f b, f c} : Finset V) ∈ B.faces :=
    hK ⟨_, ht, by simp [Finset.image_insert]⟩
  have hn := notMem_of_singleton_notMem hg (h.le hB)
  refine ⟨?_, ?_, hn, hB⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have := hf.ne hab
    have := hf.ne hac
    have := hf.ne hbc
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp_all
  · rw [image_univ_fin_four]
    ext
    simp
    tauto

include h hg hQ hf hK in
/-- The orderings of the surface are those that are negative in the cone. -/
theorem mem_boundaryOrderings_iff {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : {a, b, c} ∈ K.faces) : ![a, b, c] ∈ boundaryOrderings K f Q ↔
      ![f a, f b, f c, g] ∉ coneOrientation L B g Q := by
  obtain ⟨hi, hc, hn, hB⟩ := injective_cone h hg hf hK hab hac hbc ht
  obtain ⟨w, -, -, hw, hiff⟩ := h.exists_mem_coneOrientation_iff hg hQ hi (by
    rw [hc]
    exact (insert_mem_coneCompletion hg hn (Finset.insert_nonempty _ _)).2 hB) (i := 3) rfl
  rw [hc, Finset.erase_insert hn] at hw
  have hu : Function.update ![f a, f b, f c, g] 3 w = ![f a, f b, f c, w] := by
    funext i
    fin_cases i <;> rfl
  rw [hiff, not_not, hu]
  refine ⟨?_, fun hm => ⟨by rwa [image_univ_fin_three], w, hm⟩⟩
  rintro ⟨-, w', hw'⟩
  change ![f a, f b, f c, w'] ∈ Q at hw'
  obtain ⟨hi', hf'⟩ := hQ.1 _ hw'
  rw [image_univ_fin_four] at hf'
  rwa [← hw w' ?_ ?_]
  · have h₀ : f a ≠ w' := hi'.ne (a₁ := 0) (a₂ := 3) (by decide)
    have h₁ : f b ≠ w' := hi'.ne (a₁ := 1) (a₂ := 3) (by decide)
    have h₂ : f c ≠ w' := hi'.ne (a₁ := 2) (a₂ := 3) (by decide)
    simp [h₀.symm, h₁.symm, h₂.symm]
  · convert hf' using 1
    ext
    simp
    tauto

include h hg hQ hf hK in
/-- **The surface is coherently oriented**, and no edge of it is free. -/
theorem isCoherent_boundaryOrderings (hlink : ∀ x, (K.link {x}).IsCircle) :
    IsCoherent K (boundaryOrderings K f Q) ∧
      ∀ d : K.Dart, ¬ IsFree (boundaryOrderings K f Q) d := by
  have hO := h.isOrientation_coneOrientation hg hQ
  have hmem := fun {a b c} => mem_boundaryOrderings_iff h hg hQ hf hK (a := a) (b := b) (c := c)
  have hcone : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ K.faces →
      Function.Injective ![f a, f b, f c, g] ∧
        Finset.univ.image ![f a, f b, f c, g] ∈ (L.coneCompletion B g).faces := by
    intro a b c hab hac hbc ht
    obtain ⟨hi, hc, hn, hB⟩ := injective_cone h hg hf hK hab hac hbc ht
    rw [hc]
    exact ⟨hi, (insert_mem_coneCompletion hg hn (Finset.insert_nonempty _ _)).2 hB⟩
  have triangle : ∀ a b c, ![a, b, c] ∈ boundaryOrderings K f Q →
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ K.faces := by
    rintro a b c ⟨ht, w, hw⟩
    have hi := (hQ.1 _ hw).1
    rw [image_univ_fin_three] at ht
    exact ⟨fun e => hi.ne (a₁ := 0) (a₂ := 1) (by decide) (congrArg f e),
      fun e => hi.ne (a₁ := 0) (a₂ := 2) (by decide) (congrArg f e),
      fun e => hi.ne (a₁ := 1) (a₂ := 2) (by decide) (congrArg f e), ht⟩
  have swap : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ K.faces →
      (![a, c, b] ∈ boundaryOrderings K f Q ↔ ![a, b, c] ∉ boundaryOrderings K f Q) := by
    intro a b c hab hac hbc ht
    obtain ⟨hi, hc⟩ := hcone hab hac hbc ht
    rw [hmem hab hac hbc ht, hmem hac hab hbc.symm (by rwa [Finset.pair_comm]), not_iff_not,
      ← hO.comp_swap_mem_iff hi hc (i := 1) (j := 2) (by decide)]
    refine Eq.to_iff (congrArg (· ∈ _) (funext fun i => ?_))
    fin_cases i <;> rfl
  have rotate : ∀ a b c, ![a, b, c] ∈ boundaryOrderings K f Q →
      ![b, c, a] ∈ boundaryOrderings K f Q := by
    intro a b c hP
    obtain ⟨hab, hac, hbc, ht⟩ := triangle a b c hP
    obtain ⟨hi, hc⟩ := hcone hab hac hbc ht
    rw [hmem hab hac hbc ht] at hP
    rw [hmem hbc hab.symm hac.symm (by
      convert ht using 1
      ext
      simp
      tauto)]
    have hp := hO.comp_perm_mem_iff hi hc (Equiv.swap 0 1 * Equiv.swap 1 2)
    rw [show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)).sign = 1 by decide] at hp
    intro hm
    refine hP ((hp.1 ?_).2 rfl)
    convert hm using 1
    funext i
    fin_cases i <;> rfl
  have unique : ∀ a b c c', ![a, b, c] ∈ boundaryOrderings K f Q →
      ![a, b, c'] ∈ boundaryOrderings K f Q → c = c' := by
    intro a b c c' hP hP'
    by_contra hcc
    obtain ⟨hab, hac, hbc, ht⟩ := triangle a b c hP
    obtain ⟨-, hac', hbc', ht'⟩ := triangle a b c' hP'
    obtain ⟨hi, hc⟩ := hcone hab hac hbc ht
    obtain ⟨hi', hc'⟩ := hcone hab hac' hbc' ht'
    rw [hmem hab hac hbc ht] at hP
    rw [hmem hab hac' hbc' ht'] at hP'
    refine hP ((hO.mem_iff_notMem_of_eq_off hi hc hi' hc' 2 (hf.ne hcc) fun j hj => ?_).2 hP')
    fin_cases j <;> first | rfl | exact absurd rfl hj
  have free : ∀ d : K.Dart, ¬ IsFree (boundaryOrderings K f Q) d := by
    intro d hd
    obtain ⟨c, c', hcc, hu⟩ := (hlink d.1.1).exists_two_neighbours (v := d.1.2)
      (mem_vertices_link.2 ⟨fun e => d.2.1 (Finset.mem_singleton.1 e).symm,
        by rw [Finset.pair_comm]; exact d.2.2⟩)
    have key : ∀ u, u ≠ d.1.2 ∧ {d.1.2, u} ∈ (K.link {d.1.1}).faces →
        ![d.1.2, d.1.1, u] ∈ boundaryOrderings K f Q := by
      rintro u ⟨hu, -, hdu, ht⟩
      have h₁ : d.1.1 ≠ u := fun e => Finset.disjoint_singleton_right.1 hdu (by simp [e])
      rw [Finset.union_comm, ← Finset.insert_eq] at ht
      exact rotate _ _ _ (rotate _ _ _ ((swap _ _ _ d.2.1 h₁ hu.symm ht).2 (hd u)))
    exact hcc (unique _ _ _ _ (key c ((hu c).2 (.inl rfl))) (key c' ((hu c').2 (.inr rfl))))
  refine ⟨⟨rotate, triangle, fun a b c hab hac hbc ht => ?_, fun a b c hP hP' => ?_, unique,
    fun d hd => absurd hd (free d), fun d _ _ hd => absurd hd (free d), fun s hs => ?_, fun x => ?_,
    fun w F hF s t hs ht hs3 ht3 hws hwt hFs => ?_⟩, free⟩
  · exact or_iff_not_imp_left.2 (swap a b c hab hac hbc ht).2
  · obtain ⟨hab, hac, hbc, ht⟩ := triangle a b c hP
    exact (swap a b c hab hac hbc ht).1 hP' hP
  · rw [← Finset.card_image_of_injective s hf]
    exact h.card_le_three _ (hK ⟨s, hs, rfl⟩)
  · obtain ⟨t, ⟨-, hd, ht⟩, h2⟩ := (hlink x).exists_edge
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (h2.symm ▸ two_pos : 0 < t.card)
    exact ⟨⟨(x, y), fun e : x = y => Finset.disjoint_singleton_right.1 hd (e ▸ hy),
      (K.isRelLowerSet_faces ht).2 (by simp [Finset.insert_subset_iff, hy])
        (Finset.insert_nonempty _ _)⟩, rfl⟩
  · have split : ∀ {s : Finset (Fin n)}, s ∈ K.faces → s.card = 3 → w ∈ s → ∃ x y, x ≠ y ∧ x ≠ w ∧
        y ≠ w ∧ s = {y, x, w} := by
      intro s _ hs3 hws
      obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.1
        (show (s.erase w).card = 2 by rw [Finset.card_erase_of_mem hws, hs3])
      refine ⟨x, y, hxy, fun e => ?_, fun e => ?_, ?_⟩
      · exact Finset.notMem_erase w s (he ▸ by simp [e])
      · exact Finset.notMem_erase w s (he ▸ by simp [e])
      · rw [← Finset.insert_erase hws, he]
        ext
        simp
        tauto
    have hv : ∀ {x y}, y ≠ x → x ≠ w → {y, x, w} ∈ K.faces → x ∈ (K.link {w}).vertices :=
      fun {x y} _ hxw ht => mem_vertices_link.2 ⟨fun e => hxw (Finset.mem_singleton.1 e),
        (K.isRelLowerSet_faces ht).2 (Finset.subset_insert _ _) (Finset.insert_nonempty _ _)⟩
    obtain ⟨x, y, hxy, hxw, hyw, rfl⟩ := split hs hs3 hws
    obtain ⟨x', y', hxy', hxw', hyw', rfl⟩ := split ht ht3 hwt
    refine (hlink w).mem_of_forall_edge
      {u | ∀ a, a ≠ u → a ≠ w → {a, u, w} ∈ K.faces → F {a, u, w}}
      ⟨x, hv hxy.symm hxw hs, fun a hax haw ha => ?_⟩ (fun a b hab ha c hcb hcw hc => ?_)
      (hv hxy'.symm hxw' ht) y' hxy'.symm hyw' ht
    · exact (hF x y a hxw hxy.symm hyw hax haw hs ha).1 hFs
    · obtain rfl | hne := eq_or_ne a b
      · exact ha c hcb hcw hc
      obtain ⟨-, hd, ht⟩ := hab
      rw [Finset.insert_union, Finset.singleton_union] at ht
      simp only [Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hd
      have := ha b hne.symm (Ne.symm hd.2) (by rwa [Finset.insert_comm])
      rw [Finset.insert_comm] at this
      exact (hF b a c (Ne.symm hd.2) hne (Ne.symm hd.1) hcb hcw ht hc).1 this

/-- In a closed surface every simplex is in a triangle. -/
theorem exists_triangle_of_isCircle_link (hlink : ∀ x, (K.link {x}).IsCircle)
    {s : Finset (Fin n)} (hs : s ∈ K.faces) : ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hs).1
  obtain ⟨N, c, hN, hc, hfaces⟩ := hlink x
  have hedge : ∀ i, {c i, c (i + 1)} ∈ (K.link {x}).faces := fun i => hfaces ▸ ⟨i, .inr rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, s.erase x ⊆ {c i, c (i + 1)} := by
    obtain he | he := (s.erase x).eq_empty_or_nonempty
    · exact ⟨0, he ▸ Finset.empty_subset _⟩
    have hu : s.erase x ∈ (K.link {x}).faces := ⟨he, Finset.disjoint_singleton_right.2
      (Finset.notMem_erase x s), by rwa [Finset.union_comm, ← Finset.insert_eq,
        Finset.insert_erase hx]⟩
    rw [hfaces] at hu
    obtain ⟨i, h | h⟩ := hu
    exacts [⟨i, h ▸ by simp⟩, ⟨i, h.subset⟩]
  refine ⟨_, (hedge i).2.2, fun y hy => ?_, ?_⟩
  · obtain rfl | hyx := eq_or_ne y x
    · simp
    · exact Finset.mem_union_left _ (hi (Finset.mem_erase.2 ⟨hyx, hy⟩))
  · rw [Finset.card_union_of_disjoint (hedge i).2.1, Finset.card_singleton,
      Finset.card_pair fun h => ZMod.add_one_ne_self hN i (hc h).symm]

section Cobordism

variable {n' m : ℕ} {ι : Type} [IsEmpty ι] {K' : PreAbstractSimplicialComplex (Fin n')}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)} {source : Fin n → Fin m}
  {target : Fin n' → Fin m}

/-- **An oriented 3-manifold with two closed surfaces as boundary** is a triangulated cobordism. -/
theorem exists_relativeComplex (hs : StrictMono source) (ht : StrictMono target)
    (hne : ∀ a b, source a ≠ target b) (hK : ∀ x, (K.link {x}).IsCircle)
    (hK' : ∀ x, (K'.link {x}).IsCircle)
    (hL : IsManifoldPair L (K.map source ⊔ K'.map target)) (hQ : L.IsOrientation Q)
    (h0 : ∀ x, {x} ∈ L.faces)
    (hM : (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) L).IsCombinatorialManifoldWithBoundary 3)
    (v : ι → Fin n) (v' : ι → Fin n') :
    ∃ (P : Set (Fin 3 → Fin n)) (P' : Set (Fin 3 → Fin n')) (S : DiscClosure K P v)
      (S' : DiscClosure K' P' v') (W : RelativeComplex S S' L Q),
      W.source = source ∧ W.target = target := by
  have hi := Option.some_injective (Fin m)
  have hg : ({none} : Finset (Option (Fin m))) ∉ (L.map some).faces := by
    rintro ⟨s, hs, h : s.image some = {none}⟩
    obtain ⟨x, hx⟩ := (L.isRelLowerSet_faces hs).1
    simpa using (h ▸ Finset.mem_image_of_mem some hx : some x ∈ ({none} : Finset _))
  have key : ∀ {Q : Set (Fin 4 → Fin m)} {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)}
      {f : Fin p → Fin m}, L.IsOrientation Q → StrictMono f → (∀ x, (A.link {x}).IsCircle) →
      A.map f ≤ K.map source ⊔ K'.map target → ∀ v : ι → Fin p,
      ∃ (P : Set (Fin 3 → Fin p)) (_ : DiscClosure A P v), ∀ t w, StrictMono t →
        Finset.univ.image t ∈ A.faces → w ∉ Set.range (f ∘ t) →
          Finset.univ.image ![f (t 0), f (t 1), f (t 2), w] ∈ L.faces →
            (![f (t 0), f (t 1), f (t 2), w] ∈ Q ↔ t ∈ P) := by
    intro Q p A f hQ hf hA hle v
    obtain ⟨h, hfree⟩ := isCoherent_boundaryOrderings (hL.map hi) hg (hQ.map hi)
      (hi.comp hf.injective) (K := A) (by
        rw [← map_map]
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨s, hle hs, rfl⟩) hA
    obtain ⟨S⟩ := h.nonempty_discClosure (v := v) (fun d => absurd d.2 (hfree d))
      (fun d => absurd d.2 (hfree d)) (fun d => absurd d.2 (hfree d)) isEmptyElim
    refine ⟨_, S, fun t w ht htA hw hwL => ⟨fun h => ⟨htA, some w, _, h, ?_⟩, ?_⟩⟩
    · funext i
      fin_cases i <;> rfl
    · rintro ⟨-, w', q, hq, he⟩
      have h₀ : q 0 = f (t 0) := hi (congrFun he 0)
      have h₁ : q 1 = f (t 1) := hi (congrFun he 1)
      have h₂ : q 2 = f (t 2) := hi (congrFun he 2)
      have hq' : q = ![f (t 0), f (t 1), f (t 2), q 3] := by
        funext i
        fin_cases i <;> first | assumption | rfl
      have himg : (Finset.univ.image t).image f = {f (t 0), f (t 1), f (t 2)} := by
        rw [Finset.image_image]
        exact image_univ_fin_three _
      obtain ⟨a, ha⟩ := hL.apex _ (hle ⟨_, htA, himg⟩) (by
        rw [← himg, Finset.card_image_of_injective _ hf.injective,
          Finset.card_image_of_injective _ ht.injective]
        rfl)
      have hins : ∀ x, Finset.univ.image ![f (t 0), f (t 1), f (t 2), x] =
          insert x {f (t 0), f (t 1), f (t 2)} := fun x => by
        rw [image_univ_fin_four]
        ext
        simp
        tauto
      have hqi := (hQ.1 q hq).1
      have hqa : q 3 = a := (ha _).1 ⟨by
        rw [← h₀, ← h₁, ← h₂]
        simp [hqi.eq_iff], by
        rw [← hins, ← hq']
        exact (hQ.1 q hq).2⟩
      have hwa : w = a := (ha _).1 ⟨fun hm => hw ?_, by rwa [← hins]⟩
      · rwa [hwa, ← hqa, ← hq']
      · rw [← himg, Finset.image_image] at hm
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
        exact ⟨i, hi⟩
  have hle₀ : K.map source ≤ K.map source ⊔ K'.map target := le_sup_left
  have hle₁ : K'.map target ≤ K.map source ⊔ K'.map target := le_sup_right
  obtain ⟨P, S, hS⟩ := key hQ hs hK hle₀ v
  obtain ⟨P', S', hS'⟩ := key hQ.opposite ht hK' hle₁ v'
  have hdisj : ∀ a ∈ K.faces, ∀ a' ∈ K'.faces, a.image source ≠ a'.image target := by
    intro a ha a' _ h
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces ha).1
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem source hx)
    exact hne x y hy.symm
  refine ⟨P, P', S, S', ⟨source, target, hs, ht, h0, hM, hQ, fun s => ?_,
    fun a ha a' ha' h => absurd h (hdisj a ha a' ha'),
    fun t w ht htK hw hwL => hS t w ht htK hw hwL, fun t w ht' htK hw hwL => ?_, isEmptyElim⟩,
    rfl, rfl⟩
  · refine (ShortProofs.TuraevViroExtended.mem_boundary_onFinsupp_iff L s).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨hsL, u, hu, hsu, h3, w, -, huniq⟩
      have hB : u ∈ (K.map source ⊔ K'.map target).faces := by
        by_contra hB
        obtain ⟨a, b, hab, hiff⟩ := hL.two_apexes u hu h3 hB
        have hw : ∀ x, x = a ∨ x = b → insert x u = w := fun x hx => by
          obtain ⟨hxu, hxL⟩ := (hiff x).2 hx
          exact huniq _ ⟨hxL, Finset.subset_insert x u, by
            rw [Finset.card_insert_of_notMem hxu, h3]⟩
        exact hab ((Finset.insert_inj ((hiff a).2 (.inl rfl)).1).1
          ((hw a (.inl rfl)).trans (hw b (.inr rfl)).symm))
      exact ((K.map source ⊔ K'.map target).isRelLowerSet_faces hB).2 hsu
        (L.isRelLowerSet_faces hsL).1
    · obtain ⟨u, hu, hsu, h3⟩ : ∃ u ∈ (K.map source ⊔ K'.map target).faces, s ⊆ u ∧ u.card = 3 := by
        obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := h
        · obtain ⟨t, htK, hat, h3⟩ := exists_triangle_of_isCircle_link hK ha
          exact ⟨_, hle₀ ⟨t, htK, rfl⟩, Finset.image_subset_image hat,
            by rw [Finset.card_image_of_injective _ hs.injective, h3]⟩
        · obtain ⟨t, htK, hat, h3⟩ := exists_triangle_of_isCircle_link hK' ha
          exact ⟨_, hle₁ ⟨t, htK, rfl⟩, Finset.image_subset_image hat,
            by rw [Finset.card_image_of_injective _ ht.injective, h3]⟩
      obtain ⟨a, ha⟩ := hL.apex u hu h3
      obtain ⟨hau, haL⟩ := (ha a).2 rfl
      refine ⟨hL.le h, u, hL.le hu, hsu, h3, insert a u, ⟨haL, Finset.subset_insert a u,
        by rw [Finset.card_insert_of_notMem hau, h3]⟩, fun w ⟨hw, huw, hw4⟩ => ?_⟩
      obtain ⟨b, hb, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨huw, by rw [h3, hw4]⟩
      rw [(ha b).1 ⟨hb, hw⟩]
  · have h := hS' t w ht' htK hw hwL
    have hi : Function.Injective ![target (t 0), target (t 1), target (t 2), w] := by
      have h₀ (i j) (hij : i ≠ j) : target (t i) ≠ target (t j) :=
        ht.injective.ne (ht'.injective.ne hij)
      have h₁ (i) : target (t i) ≠ w := fun e => hw ⟨i, e⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij (h₀ _ _ (by decide))
        | exact absurd hij (h₁ _)
        | exact absurd hij.symm (h₁ _)
    rw [← h]
    exact ⟨fun h h' => h'.2.2 h, fun h' => by_contra fun h => h' ⟨hi, hwL, h⟩⟩

end Cobordism

end TuraevViro
