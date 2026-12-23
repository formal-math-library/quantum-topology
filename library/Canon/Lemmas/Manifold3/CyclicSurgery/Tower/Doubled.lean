/-
The tower of a coherent surface that does not separate.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.DoubledGroup
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Sides
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The tower of a coherent surface that does not separate

Let the group `D` of a surface with circles have two images in `J = B * F(U)`, `B` the group of
the two copies joined along one circle, so that each strand conjugates a circle of the first to
the next circle of the second.  The two copies with a formal arc between them are a band side on
`B * ⟨t⟩ * F(U)`, and the product of the surface with an interval is a second side on `C * ⟨τ⟩`.
So `J` maps to a group with an element `T` that conjugates the second image to the first and in
which the slope, the product of the `T sⱼ`, dies, injectively on `B`: a homomorphism of the HNN
extension of `J` that keeps `B`.

## Main results

* `Manifold3.CyclicSurgery.Tower.hasSections_cappedLetters`: sections of the surface with circles.
* `Manifold3.CyclicSurgery.Tower.exists_injective_doubled`

This file contains lemmas and auxiliary definitions only.
-/

open Function Monoid Port.SurfaceWord TreeSpelling TreeSpelling.CoprodInt

namespace Manifold3.CyclicSurgery.Tower

universe u

/-- **Sections along a homomorphism.**  Sections give, in an extension of a group over the same
base to which a group maps, lifts of that map with any values on the marked elements. -/
theorem HasSections.exists_hom {G G' P : Type u} [Group G] [Group G'] [Group P] {J : Type*}
    {p : G →* P} {e : J → G} (h : HasSections p e) (u : G →* G') {q : G' →* P}
    (hq : ∀ g, q (u g) = p g) {E V : Type u} [Group E] [AddCommGroup V] {π : E →* G'}
    {ι : Multiplicative (P → V) →* E} (hπ : Surjective π) (hι : Injective ι)
    (hker : π.ker = ι.range)
    (hconj : ∀ x f, x * ι (.ofAdd f) * x⁻¹ = ι (.ofAdd fun t => f ((q (π x))⁻¹ * t))) (r : J → E)
    (hr : ∀ j, π (r j) = u (e j)) :
    ∃ s : G →* E, π.comp s = u ∧ ∀ j, s (e j) = r j := by
  set X := pullback u π
  have hι' : ∀ f, π (ι f) = 1 := fun f => MonoidHom.mem_ker.1 (hker ▸ ⟨f, rfl⟩)
  let ι' : Multiplicative (P → V) →* X :=
    ((1 : Multiplicative (P → V) →* G).prod ι).codRestrict X fun f => by
      show u 1 = π (ι f)
      rw [map_one, hι']
  obtain ⟨s, hs, hsj⟩ := h X V ((MonoidHom.fst G E).comp X.subtype) ι'
    (fun g => by
      obtain ⟨x, hx⟩ := hπ (u g)
      exact ⟨⟨(g, x), hx.symm⟩, rfl⟩)
    (fun f f' hf => hι (congrArg (fun z : X => z.1.2) hf))
    (by
      ext x
      constructor
      · intro hx
        have h1 : x.1.1 = 1 := hx
        obtain ⟨f, hf⟩ : x.1.2 ∈ ι.range := hker ▸ MonoidHom.mem_ker.2 (by
          rw [← show u x.1.1 = π x.1.2 from x.2, h1, map_one])
        exact ⟨f, Subtype.ext (Prod.ext h1.symm hf)⟩
      · rintro ⟨f, rfl⟩
        rfl)
    (fun x f => Subtype.ext (Prod.ext (by simp [ι']) (by
      show x.1.2 * ι (.ofAdd f) * x.1.2⁻¹ = _
      rw [hconj, ← show u x.1.1 = π x.1.2 from x.2, hq]
      rfl)))
    (fun j => ⟨(e j, r j), (hr j).symm⟩) fun _ => rfl
  refine ⟨(MonoidHom.snd G E).comp (X.subtype.comp s), MonoidHom.ext fun g => ?_,
    fun j => by simp [hsj]⟩
  exact (show u (s g).1.1 = π (s g).1.2 from (s g).2).symm.trans
    (congrArg u (DFunLike.congr_fun hs g))

/-- What a map of free products kills is generated normally by what its two parts kill. -/
theorem ker_map_le {G G' H H' : Type*} [Group G] [Group G'] [Group H] [Group H'] {f : G →* G'}
    {h : H →* H'} (hf : Surjective f) (hh : Surjective h) (N : Subgroup (Coprod G H)) [N.Normal]
    (hN : ∀ x ∈ f.ker, Coprod.inl x ∈ N) (hN' : ∀ y ∈ h.ker, Coprod.inr y ∈ N) :
    (Coprod.map f h).ker ≤ N := by
  let π := QuotientGroup.mk' N
  let l₁ := f.liftOfSurjective hf ⟨π.comp Coprod.inl, fun x hx =>
    (QuotientGroup.eq_one_iff _).2 (hN x hx)⟩
  let l₂ := h.liftOfSurjective hh ⟨π.comp Coprod.inr, fun x hx =>
    (QuotientGroup.eq_one_iff _).2 (hN' x hx)⟩
  have hback : (Coprod.lift l₁ l₂).comp (Coprod.map f h) = π := Coprod.hom_ext
    (MonoidHom.ext fun x => by
      simp only [MonoidHom.comp_apply, Coprod.map_apply_inl, Coprod.lift_apply_inl]
      exact f.liftOfRightInverse_comp_apply _ _ ⟨π.comp Coprod.inl, _⟩ x)
    (MonoidHom.ext fun x => by
      simp only [MonoidHom.comp_apply, Coprod.map_apply_inr, Coprod.lift_apply_inr]
      exact h.liftOfRightInverse_comp_apply _ _ ⟨π.comp Coprod.inr, _⟩ x)
  intro z hz
  refine (QuotientGroup.eq_one_iff z).1 ((DFunLike.congr_fun hback z).symm.trans ?_)
  rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hz, map_one]

/-- An image of an element of a normal closure lies in each normal subgroup that holds those of
the elements. -/
theorem map_mem_of_mem_normalClosure {G H : Type*} [Group G] [Group H] (f : G →* H)
    {S : Set G} {N : Subgroup H} [N.Normal] (h : ∀ x ∈ S, f x ∈ N) {x : G}
    (hx : x ∈ Subgroup.normalClosure S) : f x ∈ N :=
  Subgroup.normalClosure_le_normal (N := N.comap f) h hx

/-- If a map kills no more than one element, so does its free product with an identity. -/
theorem ker_map_id_le {G G' H : Type*} [Group G] [Group G'] [Group H] {f : G →* G'}
    (hf : Surjective f) {b : G} (hb : f.ker ≤ Subgroup.normalClosure {b}) :
    (Coprod.map f (MonoidHom.id H)).ker ≤
      Subgroup.normalClosure {(Coprod.inl b : Coprod G H)} := by
  refine ker_map_le hf (fun x => ⟨x, rfl⟩) _ (fun x hx => ?_) fun x hx => ?_
  · refine map_mem_of_mem_normalClosure _ (fun y hy => ?_) (hb hx)
    rw [Set.mem_singleton_iff.1 hy]
    exact Subgroup.subset_normalClosure rfl
  · rw [show x = 1 from hx, map_one]
    exact one_mem _

/-- A free product of surjections is onto. -/
theorem surjective_coprodMap {G G' H H' : Type*} [Group G] [Group G'] [Group H] [Group H']
    {f : G →* G'} {h : H →* H'} (hf : Surjective f) (hh : Surjective h) :
    Surjective (Coprod.map f h) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← Coprod.range_inl_sup_range_inr]
  refine sup_le ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := hf x
    exact ⟨Coprod.inl a, Coprod.map_apply_inl ..⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := hh x
    exact ⟨Coprod.inr a, Coprod.map_apply_inr ..⟩

/-- Strand products agree if the pairs of strands do. -/
theorem strandWord_mul_congr {W : Type*} [Group W] {a a' b b' : ℕ → W}
    (h : ∀ j, b j * a j = b' j * a' j) : ∀ n, strandWord a b n = strandWord a' b' n
  | 0 => rfl
  | n + 1 => by
    show b n * a n * strandWord a b n = b' n * a' n * strandWord a' b' n
    rw [h, strandWord_mul_congr h n]

/-- A handle of the surface group has an exponent that the other letters do not see. -/
theorem exists_handleExponent {n : ℕ} {C : Type} [Group C]
    {θC : FreeGroup (Fin (n + 1) × Fin 2) →* C} (hC : Surjective θC)
    (hkerC : θC.ker = Subgroup.normalClosure {orientableWord (n + 1)}) :
    ∃ χ : C →* Multiplicative ℤ, χ (θC (FreeGroup.of (0, 0))) = .ofAdd 1 ∧
      ∀ a, a ≠ (0, 0) → χ (θC (FreeGroup.of a)) = 1 := by
  classical
  let f : FreeGroup (Fin (n + 1) × Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun a => if a = (0, 0) then .ofAdd 1 else 1
  have hle : θC.ker ≤ f.ker := hkerC.le.trans (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 (by
      simp [f, orientableWord, map_list_prod, List.map_ofFn, Function.comp_def,
        commutatorElement_def]))))
  exact ⟨θC.liftOfSurjective hC ⟨f, hle⟩,
    (θC.liftOfRightInverse_comp_apply _ _ ⟨f, hle⟩ _).trans (by simp [f]),
    fun a ha => (θC.liftOfRightInverse_comp_apply _ _ ⟨f, hle⟩ _).trans (by simp [f, ha])⟩

/-- **Sections past a free letter.**  If a group is generated freely by the image of a group
with sections and one more element, it has sections at the images of the marked elements. -/
theorem HasSections.adjoin {G G' P : Type u} [Group G] [Group G'] [Group P] {J : Type*}
    {p : G →* P} {e : J → G} (h : HasSections p e) {u : G →* G'} {t : G'} {q : G' →* P}
    (hq : ∀ g, q (u g) = p g)
    (hlift : ∀ (E : Type u) [Group E] (s : G →* E) (T : E), ∃ F : G' →* E, F.comp u = s ∧ F t = T)
    (huniq : ∀ F : G' →* G', F.comp u = u → F t = t → F = MonoidHom.id G') :
    HasSections q (u ∘ e) := by
  intro E V _ _ π ι hπ hι hker hconj r hr
  obtain ⟨T, hT⟩ := hπ t
  obtain ⟨S, hS, hSr⟩ := h.exists_hom u hq hπ hι hker hconj r hr
  obtain ⟨F, hFu, hFt⟩ := hlift E S T
  refine ⟨F, huniq _ ?_ ?_, fun j => ?_⟩
  · rw [MonoidHom.comp_assoc, hFu, hS]
  · rw [MonoidHom.comp_apply, hFt, hT]
  · exact (DFunLike.congr_fun hFu (e j)).trans (hSr j)

/-- A subgroup that injects into a free group is free. -/
theorem isFreeGroup_of_map_le {G G' : Type u} [Group G] [Group G'] {v : G →* G'} (hv : Injective v)
    {K : Subgroup G} {K' : Subgroup G'} [IsFreeGroup K'] (hle : K.map v ≤ K') : IsFreeGroup K :=
  IsFreeGroup.ofMulEquiv ((Subgroup.subgroupOfEquivOfLe hle).trans
    (K.equivMapOfInjective v hv).symm)

/-- The two copies of the circles generate normally what capping kills. -/
theorem mem_normalClosure_circles {D C : Type*} [Group D] [Group C] {cap : D →* C}
    (hsurj : Surjective cap) {m : ℕ} (hm0 : 0 < m) {c : ℕ → D} (hcm : c m = c 0)
    (hcap : cap.ker ≤ Subgroup.normalClosure (Set.range fun j : Fin m => c j))
    {e : ℕ → Coprod D D} (he0 : ∀ j, e (2 * j) = Coprod.inl (c j))
    (he1 : ∀ j, e (2 * j + 1) = Coprod.inr (c (j + 1))) {d : Coprod D D}
    (hd : Coprod.map cap cap d = 1) :
    d ∈ Subgroup.normalClosure {d' | ∃ l ≤ 2 * m, d' = e l} := by
  refine ker_map_le hsurj hsurj _ (fun x hx => ?_) (fun x hx => ?_) hd
  · refine map_mem_of_mem_normalClosure _ ?_ (hcap hx)
    rintro _ ⟨i, rfl⟩
    exact Subgroup.subset_normalClosure ⟨2 * i, by omega, (he0 i).symm⟩
  · refine map_mem_of_mem_normalClosure _ ?_ (hcap hx)
    rintro _ ⟨i, rfl⟩
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · exact Subgroup.subset_normalClosure ⟨2 * (m - 1) + 1, by omega, by
        rw [he1, Nat.sub_add_cancel hm0, hcm]; simp [h]⟩
    · exact Subgroup.subset_normalClosure ⟨2 * ((i : ℕ) - 1) + 1, by omega, by
        rw [he1, Nat.sub_add_cancel h]⟩

/-- The two copies of the circles bound, if the circles do. -/
theorem prod_circles_mem_commutator {D : Type*} [Group D] {m : ℕ} (hm0 : 0 < m) {c : ℕ → D}
    (hcm : c m = c 0) (hprod : (List.ofFn fun j : Fin m => c j).prod ∈ commutator D)
    {e : ℕ → Coprod D D} (he0 : ∀ j, e (2 * j) = Coprod.inl (c j))
    (he1 : ∀ j, e (2 * j + 1) = Coprod.inr (c (j + 1))) :
    (List.ofFn fun j : Fin m => e (2 * j) * (e (2 * j + 1))⁻¹).prod ∈ commutator (Coprod D D) := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_list_prod, List.map_ofFn, List.prod_ofFn]
    at hprod ⊢
  have hshift : ∏ j : Fin m, Abelianization.of (c ((j : ℕ) + 1)) = 1 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Fin.prod_univ_eq_prod_range (fun j => Abelianization.of (c (j + 1))),
      Finset.prod_range_succ, hcm, ← Finset.prod_range_succ' (fun j => Abelianization.of (c j)),
      ← Fin.prod_univ_eq_prod_range (fun j => Abelianization.of (c j))]
    exact hprod
  have h : ∀ (f : D →* Coprod D D) d,
      Abelianization.of (f d) = Abelianization.map f (Abelianization.of d) := fun _ _ => rfl
  simp only [Function.comp_def, he0, he1, map_mul, map_inv, h, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, ← map_prod, hshift]
  rw [show ∏ j : Fin m, Abelianization.of (c j) = 1 from hprod]
  simp

section Capped

variable {g : ℕ} {C : Type} [Group C] {θC : FreeGroup (Fin g × Fin 2) →* C}
  (hC : Surjective θC) (hkerC : θC.ker = Subgroup.normalClosure {orientableWord g})

include hC hkerC in
/-- **Sections of the surface with circles.**  Over the capped surface group they take any values
on the product of the commutators and the free letters. -/
theorem hasSections_cappedLetters (hg : 1 ≤ g) (U : Type) :
    HasSections (θC.comp (Coprod.lift (MonoidHom.id _) (1 : FreeGroup U →* _)))
      (fun o : Option U => o.elim (Coprod.inl (orientableWord g))
        fun u => Coprod.inr (FreeGroup.of u)) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  intro E V _ _ π ι hπ _ hker hconj r hr
  choose l hl using fun a => hπ (Coprod.inl (FreeGroup.of a))
  have hπl : ∀ w, π (FreeGroup.lift l w) = Coprod.inl w := DFunLike.congr_fun (show
    π.comp (FreeGroup.lift l) = Coprod.inl from FreeGroup.ext_hom _ _ fun a => by simp [hl])
  obtain ⟨l', hl', hw⟩ := exists_lift_orientableWord_eq hker hconj l
    (by simpa [hl] using
      not_isOfFinOrder_handle hkerC (isLocallyIndicable_of_orientableWord hC hkerC) 0)
    (r none) (by rw [hr none, hπl]; rfl)
  refine ⟨Coprod.lift (FreeGroup.lift l') (FreeGroup.lift fun u => r (some u)),
    Coprod.hom_ext (FreeGroup.ext_hom _ _ fun a => by simp [hl', hl])
      (FreeGroup.ext_hom _ _ fun u => by simp [hr]), ?_⟩
  rintro (_ | u)
  · simp [hw]
  · simp

end Capped

variable {g : ℕ} {B C D U : Type} [Group B] [Group C] [Group D]
  {θB : FreeGroup ((Fin g × Fin 2) ⊕ (Fin g × Fin 2)) →* B} {θC : FreeGroup (Fin g × Fin 2) →* C}
  (hB : Surjective θB) (hkerB : θB.ker = Subgroup.normalClosure {doubledRelator g})
  (hC : Surjective θC) (hkerC : θC.ker = Subgroup.normalClosure {orientableWord g})
  {p : B →* Coprod C C} (hpl : p.comp (θB.comp (FreeGroup.map Sum.inl)) = Coprod.inl.comp θC)
  (hpr : p.comp (θB.comp (FreeGroup.map Sum.inr)) = Coprod.inr.comp θC)

include hB hkerB hC hkerC hpl hpr in
/-- The map of `B * ⟨t⟩ * F(U)` that kills the letters has free kernel over `(C * C) * ⟨t⟩`. -/
theorem isFreeGroup_ker_arc (hg : 1 ≤ g) {Z : Type} [Group Z]
    {Φ : CoprodInt (Coprod C C) →* Z} (hΦinj : Injective Φ) :
    IsFreeGroup (MonoidHom.ker (G := Coprod (CoprodInt B) (FreeGroup U))
      ((Φ.comp (Coprod.map p (MonoidHom.id _))).comp
        (Coprod.lift (MonoidHom.id (CoprodInt B)) (1 : FreeGroup U →* CoprodInt B)))) := by
  classical
  let _ : MulOneClass (CoprodInt B) := Group.toDivInvMonoid.toMulOneClass
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  let kill' := Coprod.lift (MonoidHom.id (CoprodInt B)) (1 : FreeGroup U →* CoprodInt B)
  let t : Coprod (CoprodInt B) (FreeGroup U) := Coprod.inl gen
  obtain ⟨χC, hχ1, hχ0⟩ := exists_handleExponent hC hkerC
  let v : Coprod (CoprodInt B) (FreeGroup U) →* Coprod B (FreeGroup (Option U)) := Coprod.lift
    (Coprod.lift Coprod.inl (zpowersHom _ (Coprod.inr (FreeGroup.of none))))
    (Coprod.inr.comp (FreeGroup.map some))
  let w : Coprod B (FreeGroup (Option U)) →* Coprod (CoprodInt B) (FreeGroup U) := Coprod.lift
    (Coprod.inl.comp Coprod.inl)
    (FreeGroup.lift fun o => o.elim t fun x => Coprod.inr (FreeGroup.of x))
  have hwv : ∀ x, w (v x) = x := DFunLike.congr_fun (show w.comp v = MonoidHom.id _ from
    Coprod.hom_ext
      (Coprod.hom_ext (MonoidHom.ext fun x => by simp [w, v])
        (MonoidHom.ext_mint (by simp [w, v, t, gen])))
      (FreeGroup.ext_hom _ _ fun x => by simp [w, v]))
  let χK : CoprodInt (Coprod C C) →* Multiplicative ℤ := Coprod.lift (Coprod.lift χC 1) 1
  let χ := (χK.comp (Coprod.map p (MonoidHom.id _))).comp (kill'.comp w)
  have hl : ∀ a, p (θB (FreeGroup.of (Sum.inl a))) = Coprod.inl (θC (FreeGroup.of a)) := fun a => by
    simpa using DFunLike.congr_fun hpl (FreeGroup.of a)
  have hr : ∀ a, p (θB (FreeGroup.of (Sum.inr a))) = Coprod.inr (θC (FreeGroup.of a)) := fun a => by
    simpa using DFunLike.congr_fun hpr (FreeGroup.of a)
  have hχ : IsFreeGroup χ.ker := by
    refine isFreeGroup_ker_doubled hB hkerB χ 0 rfl ?_ ?_ ?_
    · simp [χ, χK, kill', w, hl, hχ1]
    · rintro (a | a) ha
      · simp [χ, χK, kill', w, hl, hχ0 a (by simpa using ha)]
      · simp [χ, χK, kill', w, hr]
    · rintro (_ | x) <;> simp [χ, χK, kill', w, t, gen]
  refine isFreeGroup_of_map_le (LeftInverse.injective hwv) (K' := χ.ker) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' : Coprod.map p (MonoidHom.id _) (kill' x) = 1 := hΦinj (by
    rw [map_one]; exact hx)
  simp [χ, hwv, hx']

omit [Group B] in
include hC hkerC in
/-- **The product with an interval** is a second side on `C * ⟨τ⟩`. -/
theorem nonempty_sideData_product (cap : D →* C) (hsurj : Surjective cap) {m : ℕ} (hm0 : 0 < m)
    (c : ℕ → D) (hcm : c m = c 0) (he : ∀ j ≤ m, cap (c j) = 1)
    (hcap : cap.ker ≤ Subgroup.normalClosure (Set.range fun j : Fin m => c j))
    (hD : HasSections cap fun j : Fin m => c j) :
    Nonempty (SideData (conjIncl D) (fun _ : ℕ => (gen : CoprodInt D)⁻¹)
      (fun j : Fin m => Coprod.inr (c ((j : ℕ) + 1))) (Coprod.map cap cap)) := by
  let fm : Coprod D D →* CoprodInt D := conjIncl D
  let em : Fin m → Coprod D D := fun j => Coprod.inr (c ((j : ℕ) + 1))
  let cap' := Coprod.map cap cap
  let sh : Fin m → Fin m := fun j => ⟨((j : ℕ) + 1) % m, Nat.mod_lt _ hm0⟩
  have hsh : Injective sh := fun i j hij => by
    have h : ((i : ℕ) + 1) ≡ ((j : ℕ) + 1) [MOD m] := congrArg Fin.val hij
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' 1 h) i.2 j.2)
  have hcsh : ∀ j : Fin m, c (sh j) = c ((j : ℕ) + 1) := fun j => by
    rcases eq_or_lt_of_le (show (j : ℕ) + 1 ≤ m from j.2) with h | h
    · simp [sh, h, hcm]
    · simp [sh, Nat.mod_eq_of_lt h]
  let pm : CoprodInt D →* CoprodInt C := Coprod.map cap (MonoidHom.id _)
  have hfm : ∀ d, pm (fm d) = conjIncl C (cap' d) := DFunLike.congr_fun (show
    pm.comp fm = (conjIncl C).comp cap' from Coprod.hom_ext
      (MonoidHom.ext fun d => by simp [pm, fm, conjIncl, cap'])
      (MonoidHom.ext fun d => by simp [pm, fm, conjIncl, cap']))
  have hex : ∀ x, (Coprod.lift 1 (MonoidHom.id _) : CoprodInt C →* Multiplicative ℤ)
      (conjIncl C x) = 1 := DFunLike.congr_fun (show
        (Coprod.lift 1 (MonoidHom.id _) : CoprodInt C →* Multiplicative ℤ).comp (conjIncl C) = 1
        from Coprod.hom_ext (MonoidHom.ext fun x => by simp [conjIncl])
          (MonoidHom.ext fun x => by simp [conjIncl]))
  refine ⟨
    { A := CoprodInt C
      A₀ := ⊤
      isLocallyIndicable := (CoprodInt.isLocallyIndicable
        (isLocallyIndicable_of_orientableWord hC hkerC)).of_injective _
        (Subgroup.subtype_injective _)
      emb := (conjIncl C).codRestrict ⊤ fun _ => trivial
      injective_emb := fun _ _ h => conjIncl_injective C (congrArg Subtype.val h)
      pm := pm
      pm_f := hfm
      α := fun _ => ⟨gen⁻¹, trivial⟩
      pm_str := fun _ _ => by simp [pm, gen]
      notMem := fun _ _ ⟨x, hx⟩ => by
        have h := congrArg (Coprod.lift 1 (MonoidHom.id _) : CoprodInt C →* Multiplicative ℤ)
          (congrArg Subtype.val hx)
        change (Coprod.lift 1 (MonoidHom.id _) : CoprodInt C →* Multiplicative ℤ)
          (conjIncl C x) = _ at h
        simp [hex, gen] at h
      sections := ((((hD.restrict sh hsh).comp_injective
          (ι := Coprod.inl) Coprod.inl_injective).adjoin (G' := CoprodInt D) (u := Coprod.inl)
            (t := gen) (q := pm) (fun d => by simp [pm])
          (fun E _ S T => ⟨Coprod.lift S (zpowersHom _ T), Coprod.lift_comp_inl .., by simp [gen]⟩)
          fun F hF hFt => Coprod.hom_ext hF (MonoidHom.ext_mint hFt)).congr
        (fun _ => gen) (fun _ => 1) (fun _ => Or.inl rfl)
        (fun j => by simp [conjIncl, hcsh])
        fun j => by simp [pm, hcsh, he _ (show (j : ℕ) + 1 ≤ m from j.2)])
      ker_le := ker_map_le hsurj (fun x => ⟨x, rfl⟩) _
        (fun x hx => map_mem_of_mem_normalClosure _ (by
            rintro _ ⟨i, rfl⟩
            obtain ⟨j, rfl⟩ := (Finite.surjective_of_injective hsh) i
            have h := Subgroup.normalClosure_normal.conj_mem _
              (Subgroup.subset_normalClosure (Set.mem_range_self j) :
                fm (em j) ∈ Subgroup.normalClosure (Set.range fun j => fm (em j))) gen⁻¹
            simpa [em, fm, conjIncl, hcsh, mul_assoc] using h) (hcap hx))
        fun x hx => by rw [show x = 1 from hx, map_one]; exact one_mem _
      range_le := fun x _ => surjective_coprodMap hsurj (fun x => ⟨x, rfl⟩) x }⟩

include hB hkerB hC hkerC hpl hpr in
/-- **The tower of a coherent surface that does not separate.**  If the first copies of the
circles are, up to conjugation and inversion, the letters and one that becomes the circle of `B`
when the letters are killed, `J = B * F(U)` maps to a group with an element that conjugates the
second copy of the surface to the first and in which the slope at distance `dist ≥ 2` dies,
injectively on `B`. -/
theorem exists_injective_doubled (hg : 1 ≤ g) (jp jm : D →* Coprod B (FreeGroup U)) (cap : D →* C)
    (hjp : ∀ d, p (Coprod.lift (MonoidHom.id B) 1 (jp d)) = Coprod.inl (cap d))
    (hjm : ∀ d, p (Coprod.lift (MonoidHom.id B) 1 (jm d)) = Coprod.inr (cap d))
    (hsurj : Surjective cap) {m : ℕ} (hm0 : 0 < m) (c : ℕ → D) (hcm : c m = c 0)
    (he : ∀ j < m, cap (c j) = 1)
    (hcap : cap.ker ≤ Subgroup.normalClosure (Set.range fun j : Fin m => c j))
    (hD : HasSections cap fun j : Fin m => c j)
    (hprod : (List.ofFn fun j : Fin m => c j).prod ∈ commutator D)
    (s : ℕ → Coprod B (FreeGroup U)) (conj : ∀ j < m, s j * jp (c j) * (s j)⁻¹ = jm (c (j + 1)))
    {σ : Fin m → Option U} (hσ : Bijective σ)
    (hnone : ∀ j, σ j = none → ∃ (z : B) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Coprod.lift (MonoidHom.id B) (1 : FreeGroup U →* B) (jp (c (j : ℕ))) =
        z * θB (FreeGroup.map Sum.inl (orientableWord g)) ^ ε * z⁻¹)
    (hsome : ∀ j u, σ j = some u → ∃ (z : Coprod B (FreeGroup U)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      jp (c (j : ℕ)) = z * Coprod.inr (FreeGroup.of u) ^ ε * z⁻¹)
    {dist : ℕ} (hdist : 2 ≤ dist) {k : ℤ} (hk : IsCoprime k (dist : ℤ)) :
    ∃ (W : Type) (_ : Group W) (ψ : Coprod B (FreeGroup U) →* W) (T : W),
      (∀ d, T * ψ (jm d) * T⁻¹ = ψ (jp d)) ∧
      strandWord (fun j => ψ (s j)) (fun _ => T) m ^ dist * ψ (jp (c 0)) ^ k = 1 ∧
      Injective (ψ.comp Coprod.inl) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  set b := θB (FreeGroup.map Sum.inl (orientableWord (n + 1)))
  set kill := Coprod.lift (MonoidHom.id B) (1 : FreeGroup U →* B)
  have hb : p b = 1 := by
    rw [show p b = Coprod.inl (θC (orientableWord (n + 1))) from DFunLike.congr_fun hpl _,
      show θC (orientableWord (n + 1)) = 1 from MonoidHom.mem_ker.1
        (hkerC ▸ Subgroup.subset_normalClosure rfl), map_one]
  have hps := surjective_doubled hC hpl hpr
  have he' : ∀ j ≤ m, cap (c j) = 1 := fun j hj => by
    rcases hj.lt_or_eq with h | rfl
    exacts [he j h, hcm ▸ he 0 hm0]
  -- the second copy as seen past the arc
  let θ : Coprod C C →* CoprodInt (Coprod C C) := Coprod.lift (Coprod.inl.comp Coprod.inl)
    ((MulAut.conj gen⁻¹).toMonoidHom.comp (Coprod.inl.comp Coprod.inr))
  let Φ : CoprodInt (Coprod C C) →* CoprodInt (Coprod C C) := Coprod.lift θ Coprod.inr
  let Φ' : CoprodInt (Coprod C C) →* CoprodInt (Coprod C C) := Coprod.lift
    (Coprod.lift (Coprod.inl.comp Coprod.inl)
      ((MulAut.conj gen).toMonoidHom.comp (Coprod.inl.comp Coprod.inr))) Coprod.inr
  have hΦ' : ∀ x, Φ' (Φ x) = x := DFunLike.congr_fun (show Φ'.comp Φ = MonoidHom.id _ from
    Coprod.hom_ext (Coprod.hom_ext (MonoidHom.ext fun x => by simp [Φ, Φ', θ])
      (MonoidHom.ext fun x => by simp [Φ, Φ', θ, mul_assoc]))
      (MonoidHom.ext fun x => by simp [Φ, Φ']))
  have hΦ : ∀ x, Φ (Φ' x) = x := DFunLike.congr_fun (show Φ.comp Φ' = MonoidHom.id _ from
    Coprod.hom_ext (Coprod.hom_ext (MonoidHom.ext fun x => by simp [Φ, Φ', θ])
      (MonoidHom.ext fun x => by simp [Φ, Φ', θ, mul_assoc]))
      (MonoidHom.ext fun x => by simp [Φ, Φ']))
  have hΦinj : Injective Φ := LeftInverse.injective hΦ'
  have hθinj : Injective θ := fun x y h => Coprod.inl_injective (hΦinj (by simpa [Φ] using h))
  -- the band side
  let _ : MulOneClass (CoprodInt B) := Group.toDivInvMonoid.toMulOneClass
  let kill' := Coprod.lift (MonoidHom.id (CoprodInt B)) (1 : FreeGroup U →* CoprodInt B)
  let q : CoprodInt B →* CoprodInt (Coprod C C) := Φ.comp (Coprod.map p (MonoidHom.id _))
  let proj := q.comp kill'
  let u : Coprod B (FreeGroup U) →* Coprod (CoprodInt B) (FreeGroup U) :=
    Coprod.map Coprod.inl (MonoidHom.id _)
  let t : Coprod (CoprodInt B) (FreeGroup U) := Coprod.inl gen
  have hkill : ∀ x, kill' (u x) = Coprod.inl (kill x) := DFunLike.congr_fun (show
    kill'.comp u = Coprod.inl.comp kill from Coprod.hom_ext
      (MonoidHom.ext fun x => by simp [kill', u, kill])
      (FreeGroup.ext_hom _ _ fun x => by simp [kill', u, kill]))
  have hproj : ∀ x, proj (u x) = θ (p (kill x)) := fun x => by
    simp [proj, q, Φ, hkill]
  have hprojt : proj t = gen := by simp [proj, q, Φ, t, kill']
  let ip : Coprod D D →* Coprod (CoprodInt B) (FreeGroup U) :=
    Coprod.lift (u.comp jp) ((MulAut.conj t).toMonoidHom.comp (u.comp jm))
  let cap' := Coprod.map cap cap
  let ex : CoprodInt (Coprod C C) →* Multiplicative ℤ := Coprod.lift 1 (MonoidHom.id _)
  have hexθ : ∀ x, ex (θ x) = 1 := DFunLike.congr_fun (show ex.comp θ = 1 from Coprod.hom_ext
    (MonoidHom.ext fun x => by simp [ex, θ]) (MonoidHom.ext fun x => by simp [ex, θ]))
  have hJ : HasSections (p.comp kill) fun j : Fin m => jp (c j) :=
    (hasSections_doubledLetters hB hkerB hC hkerC hpl hpr hg U).of_letters hσ hnone hsome hb
  -- a handle of the first copy has exponent one
  have hfree : IsFreeGroup proj.ker := isFreeGroup_ker_arc hB hkerB hC hkerC hpl hpr hg hΦinj
  have hqker : q.ker ≤ Subgroup.normalClosure {Coprod.inl b} :=
    (MonoidHom.ker_comp_of_injective _ _ hΦinj).le.trans
      (ker_map_id_le hps (ker_le_normalClosure_doubled hB hkerB hC hkerC hpl hpr))
  have hnone' : ∀ j, σ j = none → ∃ (z : CoprodInt B) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      kill' (u (jp (c (j : ℕ)))) = z * Coprod.inl b ^ ε * z⁻¹ := fun j hj => by
    obtain ⟨z, ε, hε, hz⟩ := hnone j hj
    exact ⟨Coprod.inl z, ε, hε, by rw [hkill, hz, map_mul, map_mul, map_zpow, map_inv]⟩
  have hsome' : ∀ j x, σ j = some x → ∃ (z : Coprod (CoprodInt B) (FreeGroup U)) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧ u (jp (c (j : ℕ))) = z * Coprod.inr (FreeGroup.of x) ^ ε * z⁻¹ :=
    fun j x hj => by
      obtain ⟨z, ε, hε, hz⟩ := hsome j x hj
      exact ⟨u z, ε, hε, by rw [hz]; simp [u]⟩
  obtain ⟨tube, htube⟩ := hσ.2 none
  let ep : Fin m → Coprod D D := fun j => Coprod.inl (c j)
  let em : Fin m → Coprod D D := fun j => Coprod.inr (c ((j : ℕ) + 1))
  let str : ℕ → Coprod (CoprodInt B) (FreeGroup U) := fun j => t * u (s j)
  have hip : ∀ d, proj (ip d) = Coprod.inl (cap' d) := DFunLike.congr_fun (show
    proj.comp ip = Coprod.inl.comp cap' from Coprod.hom_ext
      (MonoidHom.ext fun d => by simp [ip, cap', hproj, hjp, θ, kill])
      (MonoidHom.ext fun d => by simp [ip, cap', hproj, hprojt, hjm, θ, kill, mul_assoc]))
  let P : BandData ip str ep cap' :=
    { B := CoprodInt B
      notComm := by
        obtain ⟨χC, hχ1, -⟩ := exists_handleExponent hC hkerC
        let χ : CoprodInt B →* FreeGroup Bool :=
          Coprod.lift ((zpowersHom _ (FreeGroup.of false)).comp ((Coprod.lift χC 1).comp p))
            (zpowersHom _ (FreeGroup.of true))
        refine ⟨gen, Coprod.inl (θB (FreeGroup.of (Sum.inl (0, 0)))), fun h => ?_⟩
        have hl : p (θB (FreeGroup.of (Sum.inl ((0 : Fin (n + 1)), (0 : Fin 2))))) =
            Coprod.inl (θC (FreeGroup.of (0, 0))) := by
          simpa using DFunLike.congr_fun hpl (FreeGroup.of (0, 0))
        have h' := congrArg χ h
        simp [χ, hl, hχ1, gen] at h'
        exact absurd h' (by decide)
      U := U
      h := MonoidHom.id _
      injective_h := injective_id
      ip := ip
      h_ip := fun _ => rfl
      str := str
      h_str := fun _ _ => rfl
      proj := proj
      proj_ip := hip
      proj_str := fun j _ ⟨x, hx⟩ => by
        have h := congrArg ex hx
        simp only [str, map_mul, hproj, hexθ, hprojt, mul_one] at h
        simp [ex, gen] at h
        exact absurd (congrArg Multiplicative.toAdd h) (by simp)
      isFreeGroup_ker := hfree
      ker_le := by
        have h := ker_comp_lift_le (q := q) hσ hnone' hsome' hqker
        simpa [ep, ip] using h
      sections := ((hJ.comp_injective (ι := θ) hθinj).adjoin (u := u) (t := t) hproj
        (fun E _ S T => ⟨Coprod.lift (Coprod.lift (S.comp Coprod.inl) (zpowersHom _ T))
            (S.comp Coprod.inr),
          Coprod.hom_ext (MonoidHom.ext fun x => by simp [u]) (MonoidHom.ext fun x => by simp [u]),
          by simp [t, gen]⟩)
        fun F hF hFt => Coprod.hom_ext
          (Coprod.hom_ext
            (MonoidHom.ext fun x => by simpa [u] using DFunLike.congr_fun hF (Coprod.inl x))
            (MonoidHom.ext_mint (by simpa [t, gen] using hFt)))
          (MonoidHom.ext fun x => by simpa [u] using DFunLike.congr_fun hF (Coprod.inr x)))
      surjective_proj := by
        refine Surjective.comp (g := q) (f := kill') ?_ fun x => ⟨Coprod.inl x, by simp [kill']⟩
        exact Surjective.comp (g := Φ) (f := Coprod.map p (MonoidHom.id _))
          (fun x => ⟨Φ' x, hΦ x⟩) (surjective_coprodMap hps fun x => ⟨x, rfl⟩)
      surjective_cap := surjective_coprodMap hsurj hsurj
      tube := tube
      circle := kill' (u (jp (c (tube : ℕ))))
      proj_inl := fun z => by simp [proj, kill']
      lift_tube := by simp [ep, ip, kill']
      lift_ne := fun j hj => by
        have hne : σ j ≠ none := fun h => hj (hσ.1 (h.trans htube.symm))
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
        obtain ⟨z, ε, -, hz⟩ := hsome' j x hx
        simp [ep, ip, hz]
      isFreeGroup_ker_inl := by
        have hle : (proj.comp Coprod.inl).ker.map Coprod.inl ≤ proj.ker := by
          rintro _ ⟨x, hx, rfl⟩
          exact hx
        exact IsFreeGroup.ofMulEquiv ((Subgroup.subgroupOfEquivOfLe hle).trans
          ((proj.comp Coprod.inl).ker.equivMapOfInjective _ Coprod.inl_injective).symm)
      ker_inl_le := by
        obtain ⟨z, ε, hε, hz⟩ := hnone' tube htube
        rw [show proj.comp Coprod.inl = q from MonoidHom.ext fun x => by simp [proj, kill'], hz]
        refine hqker.trans (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_))
        have h := Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure
          (Set.mem_singleton (z * Coprod.inl b ^ ε * z⁻¹))) z⁻¹
        rcases hε with rfl | rfl
        · simpa [mul_assoc] using h
        · simpa [mul_assoc] using h }
  -- the product with an interval
  obtain ⟨N⟩ := nonempty_sideData_product hC hkerC cap hsurj hm0 c hcm he' hcap hD
  let e : ℕ → Coprod D D := fun l =>
    if l % 2 = 0 then Coprod.inl (c (l / 2)) else Coprod.inr (c (l / 2 + 1))
  have he0 : ∀ j, e (2 * j) = Coprod.inl (c j) := fun j => by simp [e]
  have he1 : ∀ j, e (2 * j + 1) = Coprod.inr (c (j + 1)) := fun j => by
    simp [e, Nat.add_mod, show (2 * j + 1) / 2 = j by omega]
  have he2 : ∀ j, e (2 * j + 2) = Coprod.inl (c (j + 1)) := fun j => he0 (j + 1)
  obtain ⟨W, _, ψp, ψm, hag, hrel, hinj⟩ := exists_injective_tube P N hm0 e
    (by rw [he0, show (e 0) = Coprod.inl (c 0) from he0 0, hcm])
    (fun j => (he0 j).symm) (fun j => (he1 j).symm)
    (fun j hj => by
      simp [he0, he1, ip, str, ← conj j hj, mul_assoc])
    (fun j _ => by simp [he1, he2, conjIncl, gen, mul_assoc])
    (fun l hl => by
      rcases Nat.even_or_odd' l with ⟨i, rfl | rfl⟩
      · simp [he0, cap', he' i (by omega)]
      · simp [he1, cap', he' (i + 1) (by omega)])
    (fun d hd => mem_normalClosure_circles hsurj hm0 hcm hcap he0 he1 hd)
    (prod_circles_mem_commutator hm0 hcm hprod he0 he1)
    hdist hk
  refine ⟨W, inferInstance, ψp.comp u, (ψm gen)⁻¹ * ψp t, fun d => ?_, ?_, fun x y hxy => ?_⟩
  · have h1 := hag (Coprod.inr d)
    have h2 := hag (Coprod.inl d)
    simp only [P, ip, conjIncl, Coprod.lift_apply_inl, Coprod.lift_apply_inr,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
      at h1 h2 ⊢
    calc (ψm gen)⁻¹ * ψp t * ψp (u (jm d)) * ((ψm gen)⁻¹ * ψp t)⁻¹
        = (ψm gen)⁻¹ * (ψp t * ψp (u (jm d)) * (ψp t)⁻¹) * ψm gen := by group
      _ = ψp (u (jp d)) := by rw [h1, h2]; group
  · rw [← hrel]
    congr 2
    exact strandWord_mul_congr (fun j => by simp [P, str, mul_assoc]) m
  · exact Coprod.inl_injective (hinj (by simpa [u] using hxy))

end Manifold3.CyclicSurgery.Tower
