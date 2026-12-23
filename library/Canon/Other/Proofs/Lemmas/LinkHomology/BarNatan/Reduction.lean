import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Filling
import Canon.Other.Proofs.LinkHomology.BarNatan.Discs

/-!
# Removing spheres, handles and tubes

Modulo the local relations of dotted cobordisms every cobordism is a combination of cobordisms
whose components are discs with at most one dot: a component with two dots vanishes, a handle is
cut at the cost of a dot, and a component with several boundary circles is cut into two.
-/

namespace Canon.BarNatan

open ComponentData Sum Cobordism

variable {n : ℕ} {S T : Smoothing n}

namespace ComponentData

/-- The boundary curve through a label. -/
def curveOf (a : Atom S T) : S.Circle ⊕ (T.Circle ⊕ Finset (Fin n)) :=
  Sum.map id (Sum.map id (closureUnder S.arc T.arc)) a

lemma boundaryCircles_eq_card_image (p : ComponentData (Atom S T)) :
    boundaryCircles p = (p.boundary.image curveOf).card := by
  show _ = (p.boundary.image (Sum.map id (Sum.map id (closureUnder S.arc T.arc)))).card
  rw [card_image_sumMap, card_image_sumMap, Finset.image_id, Finset.image_id, ← add_assoc]
  rfl

lemma mem_walls {p : ComponentData (Atom S T)} {i : Fin n} :
    i ∈ walls p ↔ inr (inr i) ∈ p.boundary := by
  simp [walls]

/-- A surface has an even number of vertical segments. -/
lemma even_card_walls {p : ComponentData (Atom S T)}
    (h : ∀ i ∈ walls p, S.arc i ∈ walls p) : Even (walls p).card := by
  have h2 : ∑ _i ∈ walls p, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun i _ => S.arc i) (fun _ _ => by decide)
      (fun i _ _ => S.arc_ne i) h fun i _ => S.arc_arc i
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  exact ZMod.natCast_eq_zero_iff_even.1 h2

variable {m : ℕ}

/-- A component with the extra circles in `s` on it. -/
def withExtra (B : Finset (Atom S T)) (s : Finset (Fin m)) (e : ℤ) (d : ℕ) :
    ComponentData (Atom S (T.addCircles (Fin m))) :=
  ⟨B.image keepIncl ∪ s.image fun i => inr (inl (inr i)), e, d⟩

@[simp] lemma keepIncl_mem_withExtra {B : Finset (Atom S T)} {s : Finset (Fin m)} {e : ℤ} {d : ℕ}
    {a : Atom S T} : keepIncl a ∈ (withExtra B s e d).boundary ↔ a ∈ B := by
  simp only [withExtra, Finset.mem_union, keepIncl_injective.mem_finset_image, or_iff_left_iff_imp,
    Finset.mem_image]
  rintro ⟨i, -, hi⟩
  rcases a with a | a | a <;> simp [keepIncl] at hi

@[simp] lemma extra_mem_withExtra {B : Finset (Atom S T)} {s : Finset (Fin m)} {e : ℤ} {d : ℕ}
    {i : Fin m} : inr (inl (inr i)) ∈ (withExtra B s e d).boundary ↔ i ∈ s := by
  simp only [withExtra, Finset.mem_union, Finset.mem_image, inr.injEq, inl.injEq, exists_eq_right,
    or_iff_right_iff_imp]
  rintro ⟨a, -, ha⟩
  rcases a with a | a | a <;> simp [keepIncl] at ha

lemma comap_withExtra (B : Finset (Atom S T)) (s : Finset (Fin m)) (e : ℤ) (d : ℕ) :
    (withExtra B s e d).comap keepIncl = ⟨B, e, d⟩ := by
  refine ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
  simp

lemma isSurface_withExtra {B : Finset (Atom S T)} {s : Finset (Fin m)} {e : ℤ} {d : ℕ}
    (hcl : ∀ i ∈ walls (⟨B, e, d⟩ : ComponentData (Atom S T)),
      S.arc i ∈ walls (⟨B, e, d⟩ : ComponentData (Atom S T)) ∧
        T.arc i ∈ walls (⟨B, e, d⟩ : ComponentData (Atom S T))) (g : ℕ)
    (hg : 2 * e + (walls (⟨B, e, d⟩ : ComponentData (Atom S T))).card =
      2 * (2 - 2 * (g : ℤ) -
        (boundaryCircles (⟨B, e, d⟩ : ComponentData (Atom S T)) + s.card : ℕ))) :
    (withExtra B s e d).IsSurface := by
  have hw : walls (withExtra B s e d) = walls (⟨B, e, d⟩ : ComponentData (Atom S T)) := by
    ext i
    rw [mem_walls, mem_walls, show (inr (inr i) : Atom S (T.addCircles (Fin m))) =
      keepIncl (inr (inr i)) from rfl, keepIncl_mem_withExtra]
  refine ⟨fun i hi => by rw [hw] at hi ⊢; exact hcl i hi, g, ?_⟩
  have h₁ : (withExtra B s e d).boundary.toLeft = B.toLeft := by
    ext c
    rw [Finset.mem_toLeft, show (inl c : Atom S (T.addCircles (Fin m))) = keepIncl (inl c) from rfl,
      keepIncl_mem_withExtra, Finset.mem_toLeft]
  have h₂ : (withExtra B s e d).boundary.toRight.toLeft = B.toRight.toLeft.disjSum s := by
    ext (c | i)
    · rw [Finset.mem_toLeft, Finset.mem_toRight, show (inr (inl (inl c)) :
          Atom S (T.addCircles (Fin m))) = keepIncl (inr (inl c)) from rfl, keepIncl_mem_withExtra]
      simp
    · rw [Finset.mem_toLeft, Finset.mem_toRight]
      show inr (inl (inr i)) ∈ (withExtra B s e d).boundary ↔ _
      simp
  have hb : boundaryCircles (withExtra B s e d) =
      boundaryCircles (⟨B, e, d⟩ : ComponentData (Atom S T)) + s.card := by
    rw [boundaryCircles, boundaryCircles, hw, h₁, h₂, Finset.card_disjSum]
    show _ + _ + _ = B.toLeft.card + B.toRight.toLeft.card +
      ((walls (⟨B, e, d⟩ : ComponentData (Atom S T))).image (closureUnder S.arc T.arc)).card + _
    rw [show (T.addCircles (Fin m)).arc = T.arc from rfl]
    omega
  rw [hw, hb]
  exact hg

/-- The picture component on the extra circles `s`. -/
def extraPiece (s : Finset (Fin m)) (e : ℤ) (d : ℕ) : ComponentData
    (Atom S (T.addCircles (Fin m))) :=
  ⟨s.image fun i => inr (inl (inr i)), e, d⟩

@[simp] lemma meets_extraPiece_withExtra {B : Finset (Atom S T)} {s t : Finset (Fin m)} {e e' : ℤ}
    {d d' : ℕ} :
    Meets (extraPiece (S := S) (T := T) t e' d') (withExtra B s e d) ↔ ∃ i ∈ t, i ∈ s := by
  simp only [meets_iff, extraPiece, Finset.exists_mem_image]
  exact exists_congr fun i => and_congr_right fun _ => extra_mem_withExtra

@[simp] lemma meets_extraPiece_extraPiece {s t : Finset (Fin m)} {e e' : ℤ} {d d' : ℕ} :
    Meets (extraPiece (S := S) (T := T) t e' d') (extraPiece (S := S) (T := T) s e d) ↔
      ∃ i ∈ t, i ∈ s := by
  simp [meets_iff, extraPiece]

lemma comap_extraPiece (s : Finset (Fin m)) (e : ℤ) (d : ℕ) :
    (extraPiece (S := S) (T := T) s e d).comap keepIncl = ⟨∅, e, d⟩ := by
  refine ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
  rcases a with a | a | a <;> simp [extraPiece, keepIncl]

/-- How far a component is from being a disc. -/
def complexity (p : ComponentData (Atom S T)) : ℕ :=
  ((2 * (2 + boundaryCircles p) - (2 * p.degree + (walls p).card) : ℤ)).toNat ^ 2 + 1

end ComponentData

namespace Cobordism

variable {f : Cobordism S T} {p : ComponentData (Atom S T)}
    {rest : Multiset (ComponentData (Atom S T))}
  {m : ℕ}

/-- Replace a component by pieces that may carry extra circles. -/
def replaceComponent (hf : f.components = p ::ₘ rest)
    (Q : Multiset (ComponentData (Atom S (T.addCircles (Fin m)))))
    (hkeep : ∀ a, Q.countP (fun q => keepIncl a ∈ q.boundary) = if a ∈ p.boundary then 1 else 0)
    (hextra : ∀ i, Q.countP (fun q => inr (inl (inr i)) ∈ q.boundary) = 1)
    (hsurf : ∀ q ∈ Q, q.IsSurface) : Cobordism S (T.addCircles (Fin m)) where
  components := rest.map (ComponentData.map keepIncl) + Q
  countP_eq_one a := by
    have hrest : ∀ b, (rest.map (ComponentData.map (keepIncl (C := Fin m)))).countP
        (fun q => keepIncl b ∈ q.boundary) = rest.countP (fun q => b ∈ q.boundary) := fun b => by
      rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      simp only [map_boundary, keepIncl_injective.mem_finset_image]
    have main : ∀ b, (rest.map (ComponentData.map (keepIncl (C := Fin m))) + Q).countP
        (fun q => keepIncl b ∈ q.boundary) = 1 := fun b => by
      rw [Multiset.countP_add, hrest, hkeep]
      have := f.countP_eq_one b
      rw [hf, Multiset.countP_cons] at this
      exact this
    rcases a with c | (c | i) | i
    · exact main (inl c)
    · exact main (inr (inl c))
    · rw [Multiset.countP_add, hextra, add_eq_right, Multiset.countP_eq_zero]
      simp only [Multiset.mem_map]
      rintro _ ⟨q, -, rfl⟩ h
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
      rcases b with b | b | b <;> simp [keepIncl] at hb
    · exact main (inr (inr i))
  isSurface q hq := by
    rcases Multiset.mem_add.1 hq with hq | hq
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
      exact (f.isSurface r (hf ▸ Multiset.mem_cons_of_mem hr)).map (S := S)
        (T := T.addCircles (Fin m)) (γ := id) Function.injective_id inl_injective
        Function.injective_id (fun _ => rfl) fun _ => rfl
    · exact hsurf q hq

lemma replaceComponent_fill (hf : f.components = p ::ₘ rest)
    (Q : Multiset (ComponentData (Atom S (T.addCircles (Fin m))))) (hkeep) (hextra) (hsurf)
    (P : Cobordism (Smoothing.ofCircles (Fin m)) Smoothing.empty) :
    ((replaceComponent hf Q hkeep hextra hsurf).comp
        (sideBySide (Cobordism.id T) P)).components =
      rest + ((P.components.map (ComponentData.map pictureIncl)).foldr insertComponent Q).map
        (ComponentData.comap keepIncl) := by
  rw [fill_components]
  show (amalgamate (rest.map (ComponentData.map keepIncl) + Q +
    P.components.map (ComponentData.map pictureIncl))).map _ = _
  have hQ : IsSeparated Q := fun a => by
    have := ((replaceComponent hf Q hkeep hextra hsurf).countP_eq_one a).le
    rw [show (replaceComponent hf Q hkeep hextra hsurf).components =
      rest.map (ComponentData.map keepIncl) + Q from rfl, Multiset.countP_add] at this
    omega
  have hrest : IsSeparated (rest.map (ComponentData.map (keepIncl (C := Fin m)))) := fun a => by
    have := ((replaceComponent hf Q hkeep hextra hsurf).countP_eq_one a).le
    rw [show (replaceComponent hf Q hkeep hextra hsurf).components =
      rest.map (ComponentData.map keepIncl) + Q from rfl, Multiset.countP_add] at this
    omega
  rw [add_assoc, amalgamate_add_of_not_meets, hrest.amalgamate_eq, amalgamate_add,
    hQ.amalgamate_eq, Multiset.map_add, Multiset.map_map]
  · congr 1
    exact (Multiset.map_congr rfl fun r _ => comap_map _ keepIncl_injective).trans
      (Multiset.map_id' _)
  · intro r hr q hq hm
    obtain ⟨a, har, haq⟩ := meets_iff.1 hm
    obtain ⟨r, hr', rfl⟩ := Multiset.mem_map.1 hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 har
    rcases Multiset.mem_add.1 hq with hq | hq
    · have hpos := Multiset.countP_pos_of_mem (p := fun q => keepIncl b ∈ q.boundary) hq haq
      rw [hkeep] at hpos
      have hbp : b ∈ p.boundary := by by_contra h; simp [h] at hpos
      have h1 := f.countP_eq_one b
      rw [hf, Multiset.countP_cons, if_pos hbp] at h1
      have := Multiset.countP_pos_of_mem (p := fun q => b ∈ q.boundary) hr' hb
      omega
    · obtain ⟨P', -, rfl⟩ := Multiset.mem_map.1 hq
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 haq
      rcases x with x | x | x
      · rcases b with b | b | b <;> simp [pictureIncl, keepIncl] at hx
      all_goals exact x.elim0

section relations

variable {k : Type*} [CommRing k]

lemma glueLocal_eq_zero {r : LocalPicture k} (hr : r ∈ dottedRelations k)
    (X : Cobordism S (T.addCircles (Fin r.1))) :
    Submodule.Quotient.mk (p := localSubmodule (dottedRelations k) S T) (glueLocal X r.2) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (glueLocal_mem hr X)

lemma sphere_eq_zero (X : Cobordism S (T.addCircles (Fin 0))) :
    localClass (dottedRelations k) (X.comp (sideBySide (Cobordism.id T) (closedSurface 0 0))) =
      0 := by
  have h := glueLocal_eq_zero (r := ⟨0, Finsupp.single (closedSurface 0 0) (1 : k)⟩)
    (by simp [dottedRelations]) X
  simp only [glueLocal, Finsupp.mapDomain_single] at h
  exact h

lemma dottedSphere_eq_one (X : Cobordism S (T.addCircles (Fin 0))) :
    localClass (dottedRelations k) (X.comp (sideBySide (Cobordism.id T) (closedSurface 0 1))) =
      localClass (dottedRelations k)
        (X.comp (sideBySide (Cobordism.id T) (Cobordism.id Smoothing.empty))) := by
  have h := glueLocal_eq_zero (r := ⟨0, Finsupp.single (closedSurface 0 1) (1 : k) -
    Finsupp.single (Cobordism.id Smoothing.empty) 1⟩) (by simp [dottedRelations]) X
  simp only [glueLocal, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
    Submodule.Quotient.mk_sub] at h
  exact sub_eq_zero.1 h

lemma twoDots_eq_zero (X : Cobordism S (T.addCircles (Fin 1))) :
    localClass (dottedRelations k) (X.comp (sideBySide (Cobordism.id T) (caps fun _ => 2))) =
      0 := by
  have h := glueLocal_eq_zero (r := ⟨1, Finsupp.single (caps fun _ : Fin 1 => 2) (1 : k)⟩)
    (by simp [dottedRelations]) X
  simp only [glueLocal, Finsupp.mapDomain_single] at h
  exact h

lemma neck_eq_add (X : Cobordism S (T.addCircles (Fin 2))) :
    localClass (dottedRelations k)
        (X.comp (sideBySide (Cobordism.id T) (tube 0 1 Fin.zero_ne_one))) =
      localClass (dottedRelations k) (X.comp (sideBySide (Cobordism.id T) (caps ![1, 0]))) +
        localClass (dottedRelations k) (X.comp (sideBySide (Cobordism.id T) (caps ![0, 1]))) := by
  have h := glueLocal_eq_zero (r := ⟨2, Finsupp.single (tube 0 1 Fin.zero_ne_one) (1 : k) -
    Finsupp.single (caps ![1, 0]) 1 - Finsupp.single (caps ![0, 1]) 1⟩)
    (by simp [dottedRelations]) X
  simp only [glueLocal, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
    Submodule.Quotient.mk_sub] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h

end relations

section pictures

variable (S T)

lemma map_pictureIncl_closedSurface (g d : ℕ) :
    (closedSurface g d).components.map (ComponentData.map (pictureIncl (S := S) (T := T))) =
      {extraPiece ∅ (2 - 2 * (g : ℤ)) d} := by
  simp [closedSurface, extraPiece, ComponentData.map]

lemma map_pictureIncl_id_empty :
    (Cobordism.id Smoothing.empty).components.map
      (ComponentData.map (pictureIncl (C := Fin 0) (S := S) (T := T))) = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun p hp => ?_
  simp only [id_components, idComponents, Multiset.mem_add, Multiset.mem_map] at hp
  obtain ⟨_, (⟨c, -, -⟩ | ⟨c, -, -⟩), -⟩ := hp <;> exact c.elim0

lemma map_pictureIncl_cap (d : Fin 1 → ℕ) :
    (caps d).components.map (ComponentData.map (pictureIncl (S := S) (T := T))) =
      {extraPiece {0} 1 (d 0)} := by
  simp [caps, extraPiece, ComponentData.map, pictureIncl]

lemma map_pictureIncl_caps (d : Fin 2 → ℕ) :
    (caps d).components.map (ComponentData.map (pictureIncl (S := S) (T := T))) =
      extraPiece {0} 1 (d 0) ::ₘ {extraPiece {1} 1 (d 1)} := by
  have h : (Finset.univ : Finset (Fin 2)).val = 0 ::ₘ {1} := by decide
  simp [caps, h, extraPiece, ComponentData.map, pictureIncl]

lemma map_pictureIncl_tube :
    (tube (0 : Fin 2) 1 Fin.zero_ne_one).components.map
      (ComponentData.map (pictureIncl (S := S) (T := T))) = {extraPiece {0, 1} 0 0} := by
  have h : (({0, 1} : Finset (Fin 2))ᶜ).val = 0 := by decide
  simp only [tube, h, Multiset.map_cons, Multiset.map_zero]
  simp [extraPiece, ComponentData.map, pictureIncl]

end pictures

end Cobordism

open Cobordism ComponentData

section span

variable {k : Type*} [CommRing k] {f : Cobordism S T} {p : ComponentData (Atom S T)}
  {rest : Multiset (ComponentData (Atom S T))}

/-- The span of the cobordisms made of discs with at most one dot. -/
noncomputable def discSpan (k : Type*) [CommRing k] (S T : Smoothing n) :
    Submodule k (LocalHom (dottedRelations k) S T) :=
  Submodule.span k {x | ∃ h : Cobordism S T, h.IsDottedDiscs ∧ x = localClass _ h}

lemma countP_singleton_withExtra {m : ℕ} (B : Finset (Atom S T)) (e : ℤ) (d : ℕ)
    (a : Atom S T) :
    ({withExtra B (Finset.univ : Finset (Fin m)) e d} : Multiset _).countP
      (fun q => keepIncl a ∈ q.boundary) = if a ∈ B then 1 else 0 := by
  rw [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
  split_ifs <;> simp_all

lemma countP_extra_singleton_withExtra {m : ℕ} (B : Finset (Atom S T)) (e : ℤ) (d : ℕ)
    (i : Fin m) :
    ({withExtra B (Finset.univ : Finset (Fin m)) e d} : Multiset _).countP
      (fun q => inr (inl (inr i)) ∈ q.boundary) = 1 := by
  rw [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
  simp

/-- Drop a sphere with a dot; a sphere without one is zero. -/
lemma sphere_reduce (hf : f.components = p ::ₘ rest) (hp : p.boundary = ∅) (he : p.degree = 2)
    (hd : p.dots ≤ 1) :
    localClass (dottedRelations k) f = 0 ∨ ∃ f' : Cobordism S T, f'.components = rest ∧
      localClass (dottedRelations k) f = localClass (dottedRelations k) f' := by
  let X := replaceComponent (m := 0) hf 0
    (fun a => by rw [Multiset.countP_zero, if_neg (hp ▸ Finset.notMem_empty a)])
    (fun i => i.elim0) fun q hq => absurd hq (Multiset.notMem_zero q)
  have hX : ∀ d, (X.comp (sideBySide (Cobordism.id T) (closedSurface 0 d))).components =
      rest + {⟨∅, 2, d⟩} := fun d => by
    simp only [X]
    rw [replaceComponent_fill, map_pictureIncl_closedSurface]
    simp [insertComponent, comap_extraPiece]
  have hfeq : f = X.comp (sideBySide (Cobordism.id T) (closedSurface 0 p.dots)) := by
    refine Cobordism.ext ?_
    rw [hX, hf, add_comm, Multiset.singleton_add]
    congr 1
    exact ComponentData.ext hp he rfl
  interval_cases h : p.dots
  · exact .inl (hfeq ▸ sphere_eq_zero X)
  · refine .inr ⟨X.comp (sideBySide (Cobordism.id T) (Cobordism.id Smoothing.empty)), ?_,
      hfeq ▸ dottedSphere_eq_one X⟩
    simp only [X]
    rw [replaceComponent_fill, map_pictureIncl_id_empty]
    simp

/-- A component with two dots is zero. -/
lemma dots_reduce (hf : f.components = p ::ₘ rest) (hd : 2 ≤ p.dots) :
    localClass (dottedRelations k) f = 0 := by
  obtain ⟨hcl, g, hg⟩ := f.isSurface p (hf ▸ Multiset.mem_cons_self _ _)
  have hs : (withExtra p.boundary (Finset.univ : Finset (Fin 1)) (p.degree - 1)
      (p.dots - 2)).IsSurface := isSurface_withExtra hcl g (by
    simp only [Finset.card_univ, Fintype.card_fin]
    show 2 * (p.degree - 1) + ((walls p).card : ℤ) = _
    change _ = 2 * (2 - 2 * (g : ℤ) - (boundaryCircles p + 1 : ℕ))
    omega)
  let X := replaceComponent (m := 1) hf _ (countP_singleton_withExtra p.boundary _ _)
    (countP_extra_singleton_withExtra p.boundary _ _) (fun q hq => Multiset.mem_singleton.1 hq ▸ hs)
  have : f = X.comp (sideBySide (Cobordism.id T) (caps fun _ => 2)) := by
    refine Cobordism.ext ?_
    rw [replaceComponent_fill, map_pictureIncl_cap, hf]
    simp only [Multiset.foldr_singleton, insertComponent, Multiset.filter_singleton,
      meets_extraPiece_withExtra, Finset.mem_singleton, Finset.mem_univ, and_true,
      exists_eq, if_true, not_true_eq_false, if_false, Multiset.empty_eq_zero,
      Multiset.sum_singleton, Multiset.map_cons, Multiset.map_zero, comap_add, comap_withExtra,
      comap_extraPiece]
    rw [add_comm rest, Multiset.cons_add, zero_add]
    congr 1
    exact ComponentData.ext (by simp) (by simp) (by simp; omega)
  rw [this]
  exact twoDots_eq_zero X

/-- A handle may be traded for a dot, twice over. -/
lemma handle_reduce (hf : f.components = p ::ₘ rest) {g : ℕ}
    (hg : 2 * p.degree + (walls p).card = 2 * (2 - 2 * (g + 1 : ℤ) - boundaryCircles p)) :
    ∃ f' : Cobordism S T, f'.components = ⟨p.boundary, p.degree + 2, p.dots + 1⟩ ::ₘ rest ∧
      localClass (dottedRelations k) f =
        localClass (dottedRelations k) f' + localClass (dottedRelations k) f' := by
  obtain ⟨hcl, -⟩ := f.isSurface p (hf ▸ Multiset.mem_cons_self _ _)
  have hs : (withExtra p.boundary (Finset.univ : Finset (Fin 2)) p.degree p.dots).IsSurface :=
    isSurface_withExtra hcl g (by
      simp only [Finset.card_univ, Fintype.card_fin]
      show 2 * p.degree + ((walls p).card : ℤ) = _
      change _ = 2 * (2 - 2 * (g : ℤ) - (boundaryCircles p + 2 : ℕ))
      omega)
  let X := replaceComponent (m := 2) hf _ (countP_singleton_withExtra p.boundary _ _)
    (countP_extra_singleton_withExtra p.boundary _ _) (fun q hq => Multiset.mem_singleton.1 hq ▸ hs)
  have htube : X.comp (sideBySide (Cobordism.id T) (tube 0 1 Fin.zero_ne_one)) = f := by
    refine Cobordism.ext ?_
    rw [replaceComponent_fill, map_pictureIncl_tube, hf]
    simp [insertComponent, Multiset.filter_singleton, comap_add, comap_withExtra, comap_extraPiece,
      add_comm rest]
    exact ComponentData.ext (by simp) (by simp) (by simp)
  have hcaps : ∀ d : Fin 2 → ℕ, d 0 + d 1 = 1 →
      (X.comp (sideBySide (Cobordism.id T) (caps d))).components =
        ⟨p.boundary, p.degree + 2, p.dots + 1⟩ ::ₘ rest := fun d hd => by
    rw [replaceComponent_fill, map_pictureIncl_caps]
    simp [insertComponent, Multiset.filter_singleton, comap_add, comap_withExtra, comap_extraPiece,
      add_comm rest]
    exact ComponentData.ext (by simp) (by simp; omega) (by simp; omega)
  refine ⟨X.comp (sideBySide (Cobordism.id T) (caps ![1, 0])), hcaps _ (by simp), ?_⟩
  conv_lhs => rw [← htube, neck_eq_add]
  congr 2
  exact Cobordism.ext ((hcaps _ (by simp)).trans (hcaps _ (by simp)).symm)

/-- A planar component with several boundary circles may be cut into two. -/
lemma split_reduce (hf : f.components = p ::ₘ rest)
    (hg : 2 * p.degree + (walls p).card = 2 * (2 - (boundaryCircles p : ℤ)))
    (hb : 2 ≤ boundaryCircles p) :
    ∃ (p₁ p₂ : ComponentData (Atom S T)) (f₁ f₂ : Cobordism S T),
      boundaryCircles p₁ = 1 ∧ boundaryCircles p₂ + 1 = boundaryCircles p ∧
      2 * p₁.degree + (walls p₁).card = 2 ∧
      2 * p₂.degree + (walls p₂).card = 2 * (2 - (boundaryCircles p₂ : ℤ)) ∧
      f₁.components = ⟨p₁.boundary, p₁.degree, p.dots + 1⟩ ::ₘ p₂ ::ₘ rest ∧
      f₂.components = ⟨p₁.boundary, p₁.degree, p.dots⟩ ::ₘ
        ⟨p₂.boundary, p₂.degree, p₂.dots + 1⟩ ::ₘ rest ∧
      localClass (dottedRelations k) f =
        localClass (dottedRelations k) f₁ + localClass (dottedRelations k) f₂ := by
  classical
  have hsurf := f.isSurface p (hf ▸ Multiset.mem_cons_self _ _)
  obtain ⟨hcl, -⟩ := hsurf
  rw [boundaryCircles_eq_card_image] at hb
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < (p.boundary.image curveOf).card by omega)
  let B₁ := p.boundary.filter fun a => curveOf a = c
  let B₂ := p.boundary.filter fun a => curveOf a ≠ c
  have hcurve : ∀ i, curveOf (S := S) (T := T) (inr (inr (S.arc i))) = curveOf (inr (inr i)) ∧
      curveOf (S := S) (T := T) (inr (inr (T.arc i))) = curveOf (inr (inr i)) := by
    intro i
    simp only [curveOf, Sum.map_inr, inr.injEq]
    rw [← orbitSet_pair, orbitSet_eq_iff, orbitSet_eq_iff]
    exact ⟨.symm _ _ (.rel _ _ ⟨S.arc, by simp, rfl⟩), .symm _ _ (.rel _ _ ⟨T.arc, by simp, rfl⟩)⟩
  have hclosed : ∀ (P : S.Circle ⊕ (T.Circle ⊕ Finset (Fin n)) → Prop) [DecidablePred P] e d,
      ∀ i ∈ walls (⟨p.boundary.filter (fun a => P (curveOf a)), e, d⟩ : ComponentData (Atom S T)),
        S.arc i ∈ walls (⟨p.boundary.filter (fun a => P (curveOf a)), e, d⟩ :
          ComponentData (Atom S T)) ∧
        T.arc i ∈ walls (⟨p.boundary.filter (fun a => P (curveOf a)), e, d⟩ :
          ComponentData (Atom S T)) := by
    intro P _ e d i hi
    simp only [mem_walls, Finset.mem_filter] at hi ⊢
    have := hcl i (mem_walls.2 hi.1)
    exact ⟨⟨mem_walls.1 this.1, (hcurve i).1 ▸ hi.2⟩, mem_walls.1 this.2, (hcurve i).2 ▸ hi.2⟩
  have hcard : ∀ e d, boundaryCircles (⟨B₁, e, d⟩ : ComponentData (Atom S T)) = 1 := fun e d => by
    rw [boundaryCircles_eq_card_image, Finset.card_eq_one]
    refine ⟨c, Finset.ext fun x => ?_⟩
    simp only [B₁, Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨a, ⟨_, h⟩, h'⟩ => h' ▸ h, fun h => ?_⟩
    obtain ⟨a, ha, hac⟩ := Finset.mem_image.1 hc
    exact ⟨a, ⟨ha, hac⟩, hac.trans h.symm⟩
  have hcard₂ : ∀ e d, boundaryCircles (⟨B₂, e, d⟩ : ComponentData (Atom S T)) + 1 =
      boundaryCircles p := fun e d => by
    rw [boundaryCircles_eq_card_image, boundaryCircles_eq_card_image,
      ← Finset.card_erase_add_one hc]
    congr 2
    ext x
    simp only [B₂, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨a, ⟨ha, h⟩, e⟩ => ⟨e ▸ h, a, ha, e⟩, fun ⟨h, a, ha, e⟩ => ⟨a, ⟨ha, e ▸ h⟩, e⟩⟩
  have hw : (walls (⟨B₁, 0, 0⟩ : ComponentData (Atom S T))).card +
      (walls (⟨B₂, 0, 0⟩ : ComponentData (Atom S T))).card = (walls p).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, mem_walls, B₁, B₂, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro i h h'
      simp only [mem_walls, B₁, B₂, Finset.mem_filter] at h h'
      exact h'.2 h.2
  obtain ⟨w, hwe⟩ := even_card_walls (p := (⟨B₁, 0, 0⟩ : ComponentData (Atom S T)))
    fun i hi => ((hclosed (· = c) 0 0) i hi).1
  set e₁ : ℤ := -(w : ℤ) with he₁
  set e₂ : ℤ := p.degree + w with he₂
  have hw₁ : ∀ e d, (walls (⟨B₁, e, d⟩ : ComponentData (Atom S T))).card = w + w := fun _ _ => hwe
  have hw₂ : ∀ e d, (walls (⟨B₂, e, d⟩ : ComponentData (Atom S T))).card =
      (walls (⟨B₂, 0, 0⟩ : ComponentData (Atom S T))).card := fun _ _ => rfl
  have hbp := hcard₂ 0 0
  rw [boundaryCircles_eq_card_image p] at hbp
  have hs₁ : (withExtra B₁ ({0} : Finset (Fin 2)) e₁ p.dots).IsSurface :=
    isSurface_withExtra (hclosed (· = c) e₁ p.dots) 0 (by
      rw [hcard, hw₁, Finset.card_singleton]; omega)
  have hs₂ : (withExtra B₂ ({1} : Finset (Fin 2)) e₂ 0).IsSurface :=
    isSurface_withExtra (hclosed (· ≠ c) e₂ 0) 0 (by
      have := hcard₂ e₂ 0
      rw [hw₂, Finset.card_singleton]; omega)
  let X := replaceComponent (m := 2) hf
    (withExtra B₁ ({0} : Finset (Fin 2)) e₁ p.dots ::ₘ {withExtra B₂ ({1} : Finset (Fin 2)) e₂ 0})
    (fun a => by
      rw [Multiset.countP_cons, Multiset.countP_eq_card_filter, Multiset.filter_singleton]
      by_cases ha : a ∈ p.boundary <;> by_cases hac : curveOf a = c <;>
        simp [B₁, B₂, ha, hac])
    (fun i => by
      rw [Multiset.countP_cons, Multiset.countP_eq_card_filter, Multiset.filter_singleton]
      fin_cases i <;> simp)
    (by simp [hs₁, hs₂])
  have htube : X.comp (sideBySide (Cobordism.id T) (tube 0 1 Fin.zero_ne_one)) = f := by
    refine Cobordism.ext ?_
    rw [replaceComponent_fill, map_pictureIncl_tube, hf]
    simp [insertComponent, Multiset.filter_singleton, comap_add,
      comap_withExtra, comap_extraPiece, add_comm rest]
    refine ComponentData.ext ?_ (by simp [e₁, e₂]) (by simp)
    simp [B₁, B₂, Finset.filter_union_filter_not_eq]
  have hcaps : ∀ d : Fin 2 → ℕ, (X.comp (sideBySide (Cobordism.id T) (caps d))).components =
      ⟨B₁, e₁ + 1, p.dots + d 0⟩ ::ₘ ⟨B₂, e₂ + 1, d 1⟩ ::ₘ rest := fun d => by
    rw [replaceComponent_fill, map_pictureIncl_caps]
    simp [insertComponent, Multiset.filter_singleton, comap_add,
      comap_withExtra, comap_extraPiece, add_comm rest]
    congr 1 <;> [skip; congr 1] <;> exact ComponentData.ext (by simp) (by simp [add_comm])
      (by simp [add_comm])
  refine ⟨⟨B₁, e₁ + 1, 0⟩, ⟨B₂, e₂ + 1, 0⟩,
    X.comp (sideBySide (Cobordism.id T) (caps ![1, 0])),
    X.comp (sideBySide (Cobordism.id T) (caps ![0, 1])), hcard _ _, hcard₂ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw₁]; dsimp only; omega
  · have := hcard₂ (e₂ + 1) 0
    rw [hw₂]; dsimp only; omega
  · rw [hcaps]; simp
  · rw [hcaps]; simp
  · conv_lhs => rw [← htube, neck_eq_add]

/-- Modulo the local relations, every cobordism is a combination of cobordisms made of discs with
at most one dot. -/
theorem localClass_mem_discSpan (f : Cobordism S T) :
    localClass (dottedRelations k) f ∈ discSpan k S T := by
  induction hN : (f.components.map complexity).sum using Nat.strong_induction_on
    generalizing f with
  | _ N ih => ?_
  by_cases hgood : f.IsDottedDiscs
  · exact Submodule.subset_span ⟨f, hgood, rfl⟩
  simp only [IsDottedDiscs, not_forall] at hgood
  obtain ⟨p, hp, hbad⟩ := hgood
  obtain ⟨rest, hf⟩ := Multiset.exists_cons_of_mem hp
  by_cases hd : 2 ≤ p.dots
  · rw [dots_reduce hf hd]; exact zero_mem _
  obtain ⟨hwall, g, hg⟩ := f.isSurface p hp
  have hc : complexity p = (4 * g + 4 * boundaryCircles p) ^ 2 + 1 := by
    rw [complexity]; congr 2; omega
  rw [hf, Multiset.map_cons, Multiset.sum_cons, hc] at hN
  rcases g with - | g
  · rcases Nat.lt_or_ge (boundaryCircles p) 2 with hb | hb
    · rcases Nat.lt_or_ge (boundaryCircles p) 1 with hb0 | hb1
      · -- a sphere
        have hb0' : boundaryCircles p = 0 := by omega
        rw [boundaryCircles_eq_card_image, Finset.card_eq_zero, Finset.image_eq_empty] at hb0'
        have hw0 : (walls p).card = 0 := by
          rw [Finset.card_eq_zero]; ext i; simp [mem_walls, hb0']
        rcases sphere_reduce (k := k) hf hb0' (by omega) (by omega) with h | ⟨f', hf', h⟩
        · rw [h]; exact zero_mem _
        · rw [h]
          exact ih (rest.map complexity).sum (by omega) f' (by rw [hf'])
      · exact absurd ⟨⟨hwall, by omega, by omega⟩, by omega⟩ hbad
    · obtain ⟨p₁, p₂, f₁, f₂, h1, h2, h3, h4, e₁, e₂, h⟩ :=
        split_reduce (k := k) hf (by omega) hb
      have hc₁ : ∀ d, complexity (⟨p₁.boundary, p₁.degree, d⟩ : ComponentData (Atom S T)) = 17 := by
        intro d
        show ((2 * (2 + boundaryCircles p₁) - (2 * p₁.degree + (walls p₁).card) : ℤ)).toNat ^ 2
          + 1 = 17
        rw [h1, h3]; rfl
      have hc₂ : ∀ d, complexity (⟨p₂.boundary, p₂.degree, d⟩ : ComponentData (Atom S T)) =
          (4 * boundaryCircles p₂) ^ 2 + 1 := by
        intro d
        show ((2 * (2 + boundaryCircles p₂) - (2 * p₂.degree + (walls p₂).card) : ℤ)).toNat ^ 2
          + 1 = _
        congr 2; omega
      rw [← h2] at hN
      rw [h]
      refine add_mem (ih _ ?_ f₁ rfl) (ih _ ?_ f₂ rfl)
      · rw [e₁, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, hc₁,
          show p₂ = ⟨p₂.boundary, p₂.degree, p₂.dots⟩ from rfl, hc₂]
        show 17 + ((4 * boundaryCircles p₂) ^ 2 + 1 + _) < N
        have : 1 ≤ boundaryCircles p₂ := by omega
        nlinarith
      · rw [e₂, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, hc₁,
          hc₂]
        have : 1 ≤ boundaryCircles p₂ := by omega
        nlinarith
  · obtain ⟨f', hf', h⟩ := handle_reduce (k := k) (g := g) hf (by push_cast at hg; omega)
    have hc' : complexity (⟨p.boundary, p.degree + 2, p.dots + 1⟩ : ComponentData (Atom S T)) =
        (4 * g + 4 * boundaryCircles p) ^ 2 + 1 := by
      show ((2 * (2 + boundaryCircles p) - (2 * (p.degree + 2) + (walls p).card) : ℤ)).toNat ^ 2
        + 1 = _
      congr 2; push_cast at hg; omega
    have hmem := ih _ ?_ f' rfl
    · rw [h]; exact add_mem hmem hmem
    · rw [hf', Multiset.map_cons, Multiset.sum_cons, hc', ← hN]
      gcongr
      omega

/-- The cobordisms made of discs with at most one dot span all morphisms. -/
theorem discSpan_eq_top : discSpan k S T = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  induction x using Submodule.Quotient.induction_on with | _ x => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single f a =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ _ (localClass_mem_discSpan f)

end span

end Canon.BarNatan
