/-
Primitive families of curves and their parallel copies on an oriented surface.
-/
import Canon.Lemmas.Algebra.ListProdOfFn
import Canon.Lemmas.Skein.Pushoff
import Canon.Lemmas.Skein.AnnulusClass
import Canon.Lemmas.Surface.SmoothPrimitive
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Primitive families of curves and their parallel copies

A family of pairwise disjoint smooth simple closed curves on a surface is primitive when no
curve bounds a disc and no two curves cobound an annulus.  In the skein algebra, every smooth
multicurve has the class of the parallel copies of a primitive family, and a family of bands no
two centre lines of which cobound an annulus is determined, with its multiplicities, by its
parallel copies up to isotopy.

* Every smooth multicurve has, in the skein algebra, the class of a monomial with positive
  exponents in the classes of a primitive family: one component is kept from each of a maximal
  set of components no two of which cobound an annulus, and curves that cobound an annulus have
  the same class.
* If the parallel copies of two families of bands with positive multiplicities are isotopic,
  and in each family no two centre lines cobound an annulus, the isotopy matches the copies;
  copies in the same band are the ones that are equal or cobound an annulus, so that the bands
  of the two families are matched, with their multiplicities, and a slide along the bands moves
  the copy that is reached back to the centre line.

## Main results

* `Skein.exists_equiv_image_eq`: a diffeomorphism carrying a disjoint union of closed curves onto
  another one matches the curves.
* `Skein.eq_of_coboundSmoothAnnulus_bandLevel`: levels, of height at most `1 / 2`, of a family of
  bands that cobound an annulus lie in the same band, if no two centre lines cobound an annulus.
* `Skein.exists_isotopy_of_smoothIsotopic_pushoff`: isotopic parallel copies come from families
  of bands matched by an isotopy, with the same multiplicities.
* `Skein.exists_primitive_family_of_isSmoothMulticurve`: the class of a smooth multicurve is a
  monomial with positive exponents in the classes of a primitive family.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A diffeomorphism carrying a finite disjoint union of smooth simple closed
curves onto another one matches the curves. -/
theorem exists_equiv_image_eq {ι ι' : Type*} [Finite ι] [Finite ι'] {c : ι → Set F}
    {c' : ι' → Set F} (hc : ∀ a, IsSmoothSimpleClosedCurve (c a))
    (hc' : ∀ a, IsSmoothSimpleClosedCurve (c' a)) (hd : Pairwise (Function.onFun Disjoint c))
    (hd' : Pairwise (Function.onFun Disjoint c')) (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F)
    (h : φ '' (⋃ a, c a) = ⋃ a, c' a) : ∃ e : ι ≃ ι', ∀ a, φ '' c a = c' (e a) := by
  -- the image of a curve is the connected component of the image of any of its points
  have key : ∀ (a : ι) (p : F), p ∈ c a → ∀ a' : ι', φ p ∈ c' a' → φ '' c a = c' a' := by
    intro a p hp a' hp'
    have h1 : connectedComponentIn (⋃ j, c j) p = c a :=
      connectedComponentIn_iUnion_of_mem (fun j => (hc j).isConnected.isPreconnected)
        (fun j => (hc j).isCompact.isClosed) hd hp
    have h2 : connectedComponentIn (⋃ j, c' j) (φ p) = c' a' :=
      connectedComponentIn_iUnion_of_mem (fun j => (hc' j).isConnected.isPreconnected)
        (fun j => (hc' j).isCompact.isClosed) hd' hp'
    have h3 := φ.toHomeomorph.image_connectedComponentIn (s := ⋃ j, c j) (x := p)
      (mem_iUnion.2 ⟨a, hp⟩)
    rw [h1] at h3
    change φ '' c a = connectedComponentIn (φ '' ⋃ j, c j) (φ p) at h3
    rw [h3, h, h2]
  have hex : ∀ a : ι, ∃ a' : ι', φ '' c a = c' a' := by
    intro a
    obtain ⟨p, hp⟩ := (hc a).nonempty
    have hφp : φ p ∈ ⋃ j, c' j := h ▸ mem_image_of_mem φ (mem_iUnion.2 ⟨a, hp⟩)
    obtain ⟨a', ha'⟩ := mem_iUnion.1 hφp
    exact ⟨a', key a p hp a' ha'⟩
  choose e he using hex
  have hinj : Function.Injective e := by
    intro a b hab
    by_contra hne
    have h1 : φ '' c a = φ '' c b := by rw [he a, he b, hab]
    have h2 : c a = c b := (image_eq_image φ.injective).1 h1
    obtain ⟨p, hp⟩ := (hc a).nonempty
    exact disjoint_left.1 (hd hne) hp (h2 ▸ hp)
  have hsurj : Function.Surjective e := by
    intro a'
    obtain ⟨q, hq⟩ := (hc' a').nonempty
    have hq' : q ∈ φ '' ⋃ j, c j := h ▸ mem_iUnion.2 ⟨a', hq⟩
    obtain ⟨p, hp, rfl⟩ := hq'
    obtain ⟨a, ha⟩ := mem_iUnion.1 hp
    refine ⟨a, ?_⟩
    by_contra hne
    have h1 : φ p ∈ c' (e a) := he a ▸ mem_image_of_mem φ ha
    exact disjoint_left.1 (hd' hne) h1 hq
  exact ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, he⟩

/-- Levels of a family of bands, of height at most `1 / 2` in absolute value, that cobound a
smooth annulus lie in the same band, when no two centre lines of the family cobound a smooth
annulus. -/
theorem eq_of_coboundSmoothAnnulus_bandLevel {n : ℕ} {b : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily (𝓡∂ 2) b)
    (hprim : ∀ i j, ¬ CoboundSmoothAnnulus (bandLevel (b i) 0) (bandLevel (b j) 0))
    {i j : Fin n} {t t' : ℝ} (ht : |t| ≤ 1 / 2) (ht' : |t'| ≤ 1 / 2)
    (h : CoboundSmoothAnnulus (bandLevel (b i) t) (bandLevel (b j) t')) : i = j := by
  by_contra hij
  obtain ⟨Ψ, hΨ1, -, hΨ⟩ := exists_isotopy_bandLevel hb
    (fun l => if l = i then t else if l = j then t' else 0)
    (fun l => by
      show |if l = i then t else if l = j then t' else 0| ≤ 1 / 2
      split_ifs
      · exact ht
      · exact ht'
      · norm_num)
  have hi : (SurfaceDiagram.timeDiffeo Ψ hΨ1 1) '' bandLevel (b i) t = bandLevel (b i) 0 := by
    have := hΨ i
    simp only [if_true] at this
    show (fun p => (Ψ (1, p)).2) '' (range fun s => b i (s, t)) = range fun s => b i (s, 0)
    rw [← range_comp]
    exact congrArg range (funext this)
  have hj : (SurfaceDiagram.timeDiffeo Ψ hΨ1 1) '' bandLevel (b j) t' = bandLevel (b j) 0 := by
    have := hΨ j
    rw [if_neg (Ne.symm hij), if_pos rfl] at this
    show (fun p => (Ψ (1, p)).2) '' (range fun s => b j (s, t')) = range fun s => b j (s, 0)
    rw [← range_comp]
    exact congrArg range (funext this)
  have h' := CoboundSmoothAnnulus.image h (SurfaceDiagram.timeDiffeo Ψ hΨ1 1)
  rw [hi, hj] at h'
  exact hprim i j h'

/-- If the parallel copies of two families of bands with positive multiplicities are isotopic,
and in each family no two centre lines cobound a smooth annulus, then an isotopy of the surface
matches the centre lines of the two families, with their multiplicities. -/
theorem exists_isotopy_of_smoothIsotopic_pushoff {n n' : ℕ} {b : Fin n → ℝ × ℝ → F}
    {b' : Fin n' → ℝ × ℝ → F} (hb : IsBandFamily (𝓡∂ 2) b) (hb' : IsBandFamily (𝓡∂ 2) b')
    (hprim : ∀ i j, ¬ CoboundSmoothAnnulus (bandLevel (b i) 0) (bandLevel (b j) 0))
    (hprim' : ∀ i j, ¬ CoboundSmoothAnnulus (bandLevel (b' i) 0) (bandLevel (b' j) 0))
    {k : Fin n → ℕ} {k' : Fin n' → ℕ} (hk : ∀ i, 1 ≤ k i) (hk' : ∀ i, 1 ≤ k' i)
    (h : SmoothIsotopic (pushoff b k) (pushoff b' k')) :
    ∃ (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
      (σ : Fin n ≃ Fin n'), (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
        ∀ i, (fun p => (Φ (1, p)).2) '' bandLevel (b i) 0 = bandLevel (b' (σ i)) 0 ∧
          k' (σ i) = k i := by
  -- the parallel copies, indexed by pairs
  let L : (Σ i : Fin n, Fin (k i)) → Set F :=
    fun a => bandLevel (b a.1) (((a.2 : ℕ) : ℝ) / (2 * (k a.1 : ℝ)))
  let L' : (Σ i : Fin n', Fin (k' i)) → Set F :=
    fun a => bandLevel (b' a.1) (((a.2 : ℕ) : ℝ) / (2 * (k' a.1 : ℝ)))
  have hone : ∀ {m : ℕ} (j : Fin m), |((j : ℕ) : ℝ) / (2 * (m : ℝ))| ≤ 1 := fun j =>
    (abs_pushoffLevel_le j).trans (by norm_num)
  have hL : ∀ a, IsSmoothSimpleClosedCurve (L a) := fun a =>
    isSmoothSimpleClosedCurve_bandLevel hb a.1 (hone a.2)
  have hL' : ∀ a, IsSmoothSimpleClosedCurve (L' a) := fun a =>
    isSmoothSimpleClosedCurve_bandLevel hb' a.1 (hone a.2)
  have hLd : Pairwise (Function.onFun Disjoint L) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    refine disjoint_bandLevel hb (hone j) (hone j') ?_
    by_cases hii : i = i'
    · subst hii
      exact Or.inr fun htt => hne (congrArg (Sigma.mk i) (pushoffLevel_injective (k i) htt))
    · exact Or.inl hii
  have hLd' : Pairwise (Function.onFun Disjoint L') := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    refine disjoint_bandLevel hb' (hone j) (hone j') ?_
    by_cases hii : i = i'
    · subst hii
      exact Or.inr fun htt => hne (congrArg (Sigma.mk i) (pushoffLevel_injective (k' i) htt))
    · exact Or.inl hii
  -- the isotopy matches the copies
  obtain ⟨Φ, hΦ1, hΦ0, hΦ⟩ := h
  set φ := SurfaceDiagram.timeDiffeo Φ hΦ1 1 with hφdef
  have hφ : φ '' (⋃ a, L a) = ⋃ a, L' a := hΦ
  obtain ⟨e, he⟩ := exists_equiv_image_eq hL hL' hLd hLd' φ hφ
  -- copies in the same band are the parallel ones
  have hpar : ∀ a a', a.1 = a'.1 ↔ a = a' ∨ CoboundSmoothAnnulus (L a) (L a') := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    constructor
    · intro hii
      change i = i' at hii
      subst hii
      by_cases hjj : j = j'
      · exact Or.inl (by rw [hjj])
      · exact Or.inr (coboundSmoothAnnulus_bandLevel hb i (hone j) (hone j')
          fun htt => hjj (pushoffLevel_injective (k i) htt))
    · rintro (hab | hab)
      · rw [hab]
      · exact eq_of_coboundSmoothAnnulus_bandLevel hb hprim (abs_pushoffLevel_le j)
          (abs_pushoffLevel_le j') hab
  have hpar' : ∀ a a', a.1 = a'.1 ↔ a = a' ∨ CoboundSmoothAnnulus (L' a) (L' a') := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    constructor
    · intro hii
      change i = i' at hii
      subst hii
      by_cases hjj : j = j'
      · exact Or.inl (by rw [hjj])
      · exact Or.inr (coboundSmoothAnnulus_bandLevel hb' i (hone j) (hone j')
          fun htt => hjj (pushoffLevel_injective (k' i) htt))
    · rintro (hab | hab)
      · rw [hab]
      · exact eq_of_coboundSmoothAnnulus_bandLevel hb' hprim' (abs_pushoffLevel_le j)
          (abs_pushoffLevel_le j') hab
  have hsymm : ∀ a, φ.symm '' L' (e a) = L a := fun a => by
    rw [← he a, image_image]
    simp
  have hfst : ∀ a a', a.1 = a'.1 ↔ (e a).1 = (e a').1 := by
    intro a a'
    rw [hpar a a', hpar' (e a) (e a'), e.apply_eq_iff_eq]
    refine or_congr Iff.rfl ⟨fun hab => ?_, fun hab => ?_⟩
    · have := CoboundSmoothAnnulus.image hab φ
      rwa [he a, he a'] at this
    · have := CoboundSmoothAnnulus.image hab φ.symm
      rwa [hsymm a, hsymm a'] at this
  -- the bijection between the bands of the two families
  let a₀ : Fin n → Σ i : Fin n, Fin (k i) := fun i => ⟨i, ⟨0, hk i⟩⟩
  let σ₀ : Fin n → Fin n' := fun i => (e (a₀ i)).1
  have hσ₀ : ∀ a, (e a).1 = σ₀ a.1 := fun a => (hfst a (a₀ a.1)).1 rfl
  have hσinj : Function.Injective σ₀ := fun i j hij => (hfst (a₀ i) (a₀ j)).2 hij
  have hσsurj : Function.Surjective σ₀ := fun i' => by
    refine ⟨(e.symm ⟨i', ⟨0, hk' i'⟩⟩).1, ?_⟩
    rw [← hσ₀, e.apply_symm_apply]
  let σ : Fin n ≃ Fin n' := Equiv.ofBijective σ₀ ⟨hσinj, hσsurj⟩
  have hcol : ∀ i, k' (σ i) = k i := by
    intro i
    have e₁ : {a : Σ i : Fin n, Fin (k i) // a.1 = i} ≃
        {a : Σ i : Fin n', Fin (k' i) // a.1 = σ₀ i} :=
      e.subtypeEquiv fun a => by
        rw [hσ₀ a]
        exact hσinj.eq_iff.symm
    exact (Fin.equiv_iff_eq.1 ⟨((Equiv.sigmaSubtype i).symm.trans e₁).trans
      (Equiv.sigmaSubtype (σ₀ i))⟩).symm
  -- apply the isotopy, then slide the copies that are reached back to the centre lines
  let g : Fin n → ℝ := fun l => (((e (a₀ l)).2 : ℕ) : ℝ) / (2 * (k' (e (a₀ l)).1 : ℝ))
  obtain ⟨Ψ, hΨ1, hΨ0, hΨ⟩ := exists_isotopy_bandLevel hb' (fun i' => g (σ.symm i'))
    (fun i' => abs_pushoffLevel_le _)
  refine ⟨Φ.trans Ψ, σ, fun x => ?_, fun p => ?_, fun i => ⟨?_, hcol i⟩⟩
  · simp [hΦ1, hΨ1]
  · simp [hΦ0, hΨ0]
  · have hfun : (fun p => ((Φ.trans Ψ) (1, p)).2) = (fun p => (Ψ (1, p)).2) ∘ φ := by
      ext p
      have h : Φ (1, p) = (1, (Φ (1, p)).2) := Prod.ext (hΦ1 _) rfl
      exact congrArg (fun x => (Ψ x).2) h
    have h0 : bandLevel (b i) 0 = L (a₀ i) := by
      show bandLevel (b i) 0 = bandLevel (b i) (((0 : ℕ) : ℝ) / (2 * (k i : ℝ)))
      rw [Nat.cast_zero, zero_div]
    have h1 : φ '' L (a₀ i) = bandLevel (b' (σ i)) (g (σ.symm (σ i))) := by
      rw [σ.symm_apply_apply]
      exact he (a₀ i)
    rw [hfun, image_comp, h0, h1]
    show (fun p => (Ψ (1, p)).2) '' (range fun s => b' (σ i) (s, g (σ.symm (σ i)))) =
      range fun s => b' (σ i) (s, 0)
    rw [← range_comp]
    exact congrArg range (funext (hΨ (σ i)))

/-- The class of the union of a family of pairwise disjoint smooth essential curves is a monomial,
with positive exponents, in the classes of a primitive family of some of these curves. -/
theorem exists_primitive_family_of_iUnion (o : Manifold.Orientation (𝓡∂ 2) F)
    (R : Type*) [CommRing R] (A : Rˣ) {N : ℕ} {c' : Fin N → Set F}
    (hc' : ∀ i, IsSmoothSimpleClosedCurve (c' i) ∧ ¬ BoundsSmoothDisk (c' i))
    (hd' : Pairwise (Function.onFun Disjoint c')) :
    ∃ (m : ℕ) (e : Fin m → Fin N) (k : Fin m → ℕ),
        Pairwise (Function.onFun Disjoint fun i => c' (e i)) ∧
        (∀ i j, ¬ CoboundSmoothAnnulus (c' (e i)) (c' (e j))) ∧ (∀ i, 1 ≤ k i) ∧
        curveClass o R A (⋃ i, c' i) =
          (List.ofFn fun i => curveClass o R A (c' (e i)) ^ k i).prod := by
  classical
  have hirr : ∀ a, ¬ CoboundSmoothAnnulus (c' a) (c' a) := fun a =>
    not_coboundSmoothAnnulus_self (c' a)
  -- a maximal set of components no two of which cobound an annulus
  obtain ⟨T, hT, hmax⟩ : ∃ T : Finset (Fin N),
      (∀ a ∈ T, ∀ a' ∈ T, ¬ CoboundSmoothAnnulus (c' a) (c' a')) ∧
        ∀ a ∉ T, ∃ t ∈ T, CoboundSmoothAnnulus (c' a) (c' t) := by
    obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun T : Finset (Fin N) =>
        ∀ a ∈ T, ∀ a' ∈ T, ¬ CoboundSmoothAnnulus (c' a) (c' a')) Finset.card
      ⟨∅, by simp⟩
    have hT := (Finset.mem_filter.1 hTmem).2
    refine ⟨T, hT, fun a ha => ?_⟩
    by_contra hcon
    push Not at hcon
    have hins : insert a T ∈ Finset.univ.filter fun T : Finset (Fin N) =>
        ∀ a ∈ T, ∀ a' ∈ T, ¬ CoboundSmoothAnnulus (c' a) (c' a') := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun b hb b' hb' => ?_⟩
      rcases Finset.mem_insert.1 hb with hba | hb
      · rcases Finset.mem_insert.1 hb' with hb'a | hb'
        · rw [hba, hb'a]
          exact hirr a
        · rw [hba]
          exact hcon b' hb'
      · rcases Finset.mem_insert.1 hb' with hb'a | hb'
        · rw [hb'a]
          exact fun h => hcon b hb h.symm
        · exact hT b hb b' hb'
    have h1 := hTmax _ hins
    rw [Finset.card_insert_of_notMem ha] at h1
    omega
  -- every component has the class of a member of the set
  have hr : ∀ a, ∃ t ∈ T, curveClass o R A (c' t) = curveClass o R A (c' a) ∧ (a ∈ T → t = a) :=
    fun a => by
      by_cases ha : a ∈ T
      · exact ⟨a, ha, rfl, fun _ => rfl⟩
      · obtain ⟨t, ht, hrel⟩ := hmax a ha
        exact ⟨t, ht, (curveClass_eq_of_coboundSmoothAnnulus o R A hrel).symm,
          fun h => absurd h ha⟩
  choose r hrT hrx hrid using hr
  set e : Fin T.card → Fin N := fun i => (T.equivFin.symm i : Fin N) with he
  have heinj : Function.Injective e := fun i j h =>
    T.equivFin.symm.injective (Subtype.ext h)
  have heT : ∀ i, e i ∈ T := fun i => (T.equivFin.symm i).2
  have hrange : ∀ a, r a ∈ range e := fun a =>
    ⟨T.equivFin ⟨r a, hrT a⟩, by simp [he]⟩
  have hcomm : ∀ a a', Commute (curveClass o R A (c' a)) (curveClass o R A (c' a')) :=
    fun a a' => by
      rcases eq_or_ne a a' with rfl | hne
      · exact Commute.refl _
      · have hi : ∀ b, ∀ x ∈ c' b, (𝓡∂ 2).IsInteriorPoint x := fun b x hx => by
          obtain ⟨γ, -, -, -, -, hγi, hγr⟩ := (hc' b).1
          rw [← hγr] at hx
          obtain ⟨t, rfl⟩ := hx
          exact hγi t
        rw [curveClass_of_forall_isInteriorPoint o R A (hi a),
          curveClass_of_forall_isInteriorPoint o R A (hi a')]
        exact SkeinAlgebra.commute_mk_ofSet_prod o R A _ _ (hd' hne)
  refine ⟨T.card, e, fun i => (Finset.univ.filter fun a => r a = e i).card,
    fun i j hij => hd' fun h => hij (heinj h),
    fun i j => hT _ (heT i) _ (heT j), fun i => ?_, ?_⟩
  · exact Finset.card_pos.2 ⟨e i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hrid _ (heT i)⟩⟩
  · rw [curveClass_iUnion o R A (fun i => (hc' i).1) hd',
      ← List.prod_ofFn_comp_eq_prod_pow_card (fun a => curveClass o R A (c' a)) hcomm r e heinj
        hrange]
    exact congrArg List.prod (congrArg List.ofFn (funext fun a => (hrx a).symm))

/-- The class of a smooth multicurve is a monomial, with positive exponents, in the classes of
a primitive family of curves. -/
theorem exists_primitive_family_of_isSmoothMulticurve (o : Manifold.Orientation (𝓡∂ 2) F)
    (R : Type*) [CommRing R] (A : Rˣ) {C : Set F} (hC : IsSmoothMulticurve C) :
    ∃ (m : ℕ) (c : Fin m → Set F) (k : Fin m → ℕ),
      (∀ i, IsSmoothSimpleClosedCurve (c i) ∧ ¬ BoundsSmoothDisk (c i)) ∧
        Pairwise (Function.onFun Disjoint c) ∧ (∀ i j, ¬ CoboundSmoothAnnulus (c i) (c j)) ∧
        (∀ i, 1 ≤ k i) ∧
        curveClass o R A C = (List.ofFn fun i => curveClass o R A (c i) ^ k i).prod := by
  obtain ⟨N, c', hc', hd', rfl⟩ := hC
  obtain ⟨m, e, k, hd, hann, hk, h⟩ := exists_primitive_family_of_iUnion o R A hc' hd'
  exact ⟨m, fun i => c' (e i), k, fun i => hc' (e i), hd, hann, hk, h⟩

end Skein
