/-
The triangulated whiskering between prescribed triangulations.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Existence
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.WhiskeredSurface
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.WhiskeredTriangulation

/-!
# Whiskering between prescribed triangulations

Let triangulations `U` of a glued surface `A` and `U'` of `B` be glued from `T` resp. `T'` and one
triangulation `R` of the surface `l` glued to both, the vertices outside `T` resp. `T'` first.
A triangulated cylinder over `A` ending in `U` and a triangulated cobordism from `T` to `T'`
then make a triangulated whiskering from the start of the cylinder to `U'` itself, whose relative
complex is the partial composite of the cylinder and of the replacement of `T` by `T'`.

## Main results

* `IsPushout.of_strictMono_inl`: a union with an isomorphic first part.
* `IsPartSwap.of_strictMono_inl`: a swap of parts into an isomorphic surface.
* `exists_vertex_map`: the vertices of `U'` in the triangulation of the whiskering.
* `exists_whiskered_cobordism_to`: the triangulated whiskering ending in `U'`.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB TuraevViro TuraevViro.Excision

noncomputable section

namespace TuraevViro.Excision

variable {a a' b c d : ℕ} {J : PreAbstractSimplicialComplex (Fin c)}
  {A : PreAbstractSimplicialComplex (Fin a)} {A' : PreAbstractSimplicialComplex (Fin a')}
  {B : PreAbstractSimplicialComplex (Fin b)} {D : PreAbstractSimplicialComplex (Fin d)}
  {i : Fin c → Fin a} {i' : Fin c → Fin a'} {j : Fin c → Fin b} {f : Fin a → Fin d}
  {g : Fin b → Fin d}

/-- A union stays one when its first part is replaced by an isomorphic complex. -/
theorem IsPushout.of_strictMono_inl (h : IsPushout J A B D i j f g) {φ : Fin a' → Fin a}
    (hφ : StrictMono φ) (hsurj : Surjective φ) (hfaces : ∀ s, s ∈ A'.faces ↔ s.image φ ∈ A.faces)
    (hi : ∀ z, φ (i' z) = i z) : IsPushout J A' B D i' j (f ∘ φ) g where
  strictMono_left := fun x y hxy => hφ.lt_iff_lt.1 (by simpa [hi] using h.strictMono_left hxy)
  strictMono_right := h.strictMono_right
  strictMono_inl := h.strictMono_inl.comp hφ
  strictMono_inr := h.strictMono_inr
  image_left_mem s hs := by
    rw [hfaces, Finset.image_image, show φ ∘ i' = i from funext hi]
    exact h.image_left_mem s hs
  image_right_mem := h.image_right_mem
  comp_eq z := (congrArg f (hi z)).trans (h.comp_eq z)
  faces_iff s := by
    rw [h.faces_iff]
    refine or_congr_left ⟨fun ⟨t, ht, hts⟩ => ?_, fun ⟨t, ht, hts⟩ => ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1
        (show t ⊆ Finset.univ.image φ from fun x _ => Finset.mem_image.2
          ((hsurj x).imp fun y hy => ⟨Finset.mem_univ y, hy⟩))
      exact ⟨u, (hfaces u).2 ht, by rw [← hts, Finset.image_image]⟩
    · exact ⟨t.image φ, (hfaces t).1 ht, by rw [← hts, Finset.image_image]⟩
  common t ht t' ht' he := by
    obtain ⟨s, hs, hs'⟩ := h.common _ ((hfaces t).1 ht) t' ht'
      (by rw [Finset.image_image]; exact he)
    refine ⟨s, hs, Finset.image_injective hφ.injective ?_⟩
    rw [Finset.image_image, show φ ∘ i' = i from funext hi, hs']
  singleton_mem_left x := by
    rw [hfaces, Finset.image_singleton]
    exact h.singleton_mem_left _
  singleton_mem_right := h.singleton_mem_right
  singleton_mem := h.singleton_mem

/-- A swap of parts stays one when the second surface is replaced by an isomorphic one with the
same orientations. -/
theorem IsPartSwap.of_strictMono_inl {nS nS' n₁ n₂ n₂' mW mM : ℕ}
    {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)}
    {KS' : PreAbstractSimplicialComplex (Fin nS')} {PS' : Set (Fin 3 → Fin nS')}
    {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)}
    {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)}
    {K₂' : PreAbstractSimplicialComplex (Fin n₂')} {P₂' : Set (Fin 3 → Fin n₂')}
    {LW : PreAbstractSimplicialComplex (Fin mW)} {M : PreAbstractSimplicialComplex (Fin mM)}
    {e : Fin nS → Fin n₁} {e' : Fin nS' → Fin n₂} {e'' : Fin nS' → Fin n₂'}
    {src : Fin nS → Fin mW} {tgt : Fin nS' → Fin mW} {q : Fin n₁ → Fin mM}
    {q' : Fin n₂ → Fin mM} {g : Fin mW → Fin mM}
    (h : IsPartSwap KS PS KS' PS' K₁ P₁ K₂ P₂ LW M e e' src tgt q q' g)
    {φ : Fin n₂' → Fin n₂} (hφ : StrictMono φ) (hsurj : Surjective φ)
    (hfaces : ∀ s, s ∈ K₂'.faces ↔ s.image φ ∈ K₂.faces) (he : ∀ z, φ (e'' z) = e' z)
    (hP : ∀ a b c, ![a, b, c] ∈ P₂' ↔ ![φ a, φ b, φ c] ∈ P₂) :
    IsPartSwap KS PS KS' PS' K₁ P₁ K₂' P₂' LW M e e'' src tgt q (q' ∘ φ) g := by
  classical
  have himg : ∀ a b c, ({a, b, c} : Finset (Fin n₂')).image φ = {φ a, φ b, φ c} := by simp
  exact
    { left := h.left
      right := h.right.of_strictMono_inl hφ hsurj hfaces he
      order_left := h.order_left
      order_right :=
        { rotate := fun a b c hp => (hP b c a).2 (h.order_right.rotate _ _ _ ((hP a b c).1 hp))
          triangle := fun a b c hp => by
            obtain ⟨h₁, h₂, h₃, hf⟩ := h.order_right.triangle _ _ _ ((hP a b c).1 hp)
            exact ⟨ne_of_apply_ne φ h₁, ne_of_apply_ne φ h₂, ne_of_apply_ne φ h₃,
              (hfaces _).2 ((himg a b c).symm ▸ hf)⟩
          positive := fun a b c hab hac hbc hf => by
            rw [hP, hP]
            exact h.order_right.positive _ _ _ (hφ.injective.ne hab) (hφ.injective.ne hac)
              (hφ.injective.ne hbc) (himg a b c ▸ (hfaces _).1 hf)
          asymm := fun a b c hp hq =>
            h.order_right.asymm _ _ _ ((hP a b c).1 hp) ((hP a c b).1 hq) }
      part_left := h.part_left
      part_right := h.part_right
      map_left := h.map_left
      map_right := fun a b c hp => by
        rw [hP, he, he, he]
        exact h.map_right a b c hp
      outside := fun a b c a' b' c' ha hb hc hf hout => by
        rw [hP]
        exact h.outside a b c _ _ _ ha hb hc hf hout
      rim_left := h.rim_left
      rim_right := h.rim_right
      seam := h.seam }

end TuraevViro.Excision

namespace ShortProofs.TuraevViroExtended

variable {N P : ClosedOrientedManifold 1} {reversed : Bool} {ι ι' : Type}
  {p : ι → N.carrier} {p' : ι' → P.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {l : BordismB N P}
  {A B : BordismB (ClosedOrientedManifold.empty 1) P}
  {W : BordismB.TwoBordism S S'} {X : BordismB.TwoBordism A B}
  {a₁ : S.carrier → A.carrier} {a₂ : l.carrier → A.carrier}
  {b₁ : S'.carrier → B.carrier} {b₂ : l.carrier → B.carrier}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  {U : SurfaceTriangulation reversed A p'} {U' : SurfaceTriangulation reversed B p'}
  {e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices}
  {e' : Fin T'.triangulation.numVertices → Fin U'.triangulation.numVertices}
  {R : TriangulationB l.carrier} {iR : Fin R.numVertices → Fin U.triangulation.numVertices}
  {iR' : Fin R.numVertices → Fin U'.triangulation.numVertices}

/-- A point of a triangulated space with a given triangulation of a part is carried by it. -/
theorem exists_map_eq_of_eq {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    (TY : TriangulationB Y) (TY' : TriangulationB Y') {c : Y' → Y}
    {i : Fin TY'.numVertices → Fin TY.numVertices} (hi : Injective i)
    (himg : ∀ s ∈ TY'.faces, s.image i ∈ TY.faces)
    (hpt : ∀ (x : stdSimplex ℝ (Fin TY'.numVertices))
      (hx : (x : Fin TY'.numVertices → ℝ) ∈ TY'.complex.stdRealization)
      (hy : (stdSimplex.map i x : Fin TY.numVertices → ℝ) ∈ TY.complex.stdRealization),
      TY.toHomeomorph ⟨_, hy⟩ = c (TY'.toHomeomorph ⟨_, hx⟩))
    {x : stdSimplex ℝ (Fin TY.numVertices)}
    (hx : (x : Fin TY.numVertices → ℝ) ∈ TY.complex.stdRealization) {q : Y'}
    (hq : c q = TY.toHomeomorph ⟨_, hx⟩) :
    ∃ (z : stdSimplex ℝ (Fin TY'.numVertices))
      (hz : (z : Fin TY'.numVertices → ℝ) ∈ TY'.complex.stdRealization),
      TY'.toHomeomorph ⟨_, hz⟩ = q ∧ stdSimplex.map i z = x := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := TY'.toHomeomorph.surjective q
  let z' : stdSimplex ℝ (Fin TY'.numVertices) :=
    ⟨z, TY'.complex.realization_subset_stdSimplex hz⟩
  exact ⟨z', hz, rfl, eq_of_point_eq TY
    ((hpt z' hz (map_mem_stdRealization (K := TY'.complex) (L := TY.complex) (f := i) hi himg
      (x := z') hz)).trans hq)⟩

/-- Positive orderings go along a bijection of vertices that keeps the points. -/
theorem isPositiveOrdering_of_points {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {d : ℕ} [NeZero d]
    {T T' : TriangulationB M} {φ : Fin T.numVertices → Fin T'.numVertices} (hφ : Injective φ)
    (hfaces : ∀ s ∈ T.faces, s.image φ ∈ T'.faces)
    (hpt : ∀ (x : stdSimplex ℝ (Fin T.numVertices))
      (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
      (hy : (stdSimplex.map φ x : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization),
      T'.toHomeomorph ⟨_, hy⟩ = T.toHomeomorph ⟨_, hx⟩)
    {s : Fin (d + 1) → Fin T.numVertices} (h : T.IsPositiveOrdering o s) :
    T'.IsPositiveOrdering o (φ ∘ s) := by
  obtain ⟨hi, hs, F, hF, hFp⟩ := h
  have hs' : Finset.univ.image (φ ∘ s) ∈ T'.faces := by
    rw [← Finset.image_image]
    exact hfaces _ hs
  refine ⟨hφ.comp hi, hs', F, fun t => ?_, hFp⟩
  have hm := T.complex.map_mem_realization s hs
    (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j)) (TriangulationB.barycentric t)
  have he := stdSimplex.map_comp_apply s φ (TriangulationB.barycentric t)
  refine (hF t).trans ((hpt _ hm (map_mem_stdRealization (K := T.complex) (L := T'.complex) hφ
    hfaces hm)).symm.trans (congrArg T'.toHomeomorph (Subtype.ext ?_)))
  exact congrArg (fun w : stdSimplex ℝ (Fin T'.numVertices) => w.1) he

variable {Vspace : Type} [TopologicalSpace Vspace] {V : TriangulationB Vspace}
  {κ : B.carrier → Vspace} {kT : Fin T'.triangulation.numVertices → Fin V.numVertices}
  {kR : Fin R.numVertices → Fin V.numVertices}

/-- **The vertices of a glued surface in a larger triangulation.**  If the two parts of the glued
surface map into the larger triangulation, increasingly, compatibly with the points and with the
vertices outside the first part below it, then so does the glued surface. -/
theorem exists_vertex_map (hB : BordismB.IsGluing S' l B b₁ b₂) (he' : StrictMono e')
    (he'U : ∀ s ∈ T'.triangulation.faces, s.image e' ∈ U'.triangulation.faces)
    (he'p : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e' x : Fin U'.triangulation.numVertices → ℝ) ∈
        U'.triangulation.complex.stdRealization),
      U'.triangulation.toHomeomorph ⟨_, hy⟩ = b₁ (T'.triangulation.toHomeomorph ⟨_, hx⟩))
    (hiR' : StrictMono iR')
    (hiR'U : ∀ s ∈ R.faces, s.image iR' ∈ U'.triangulation.faces)
    (hiR'p : ∀ (x : stdSimplex ℝ (Fin R.numVertices))
      (hx : (x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization)
      (hy : (stdSimplex.map iR' x : Fin U'.triangulation.numVertices → ℝ) ∈
        U'.triangulation.complex.stdRealization),
      U'.triangulation.toHomeomorph ⟨_, hy⟩ = b₂ (R.toHomeomorph ⟨_, hx⟩))
    (hlow' : ∀ x, iR' x ∉ range e' → ∀ z, iR' x < e' z)
    (hkT : StrictMono kT) (hkR : StrictMono kR)
    (hlowV : ∀ x, iR' x ∉ range e' → ∀ z, kR x < kT z)
    (hpT : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization),
      ∃ hy : (stdSimplex.map kT x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
        V.toHomeomorph ⟨_, hy⟩ = κ (b₁ (T'.triangulation.toHomeomorph ⟨_, hx⟩)))
    (hpR : ∀ (x : stdSimplex ℝ (Fin R.numVertices))
      (hx : (x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization),
      ∃ hy : (stdSimplex.map kR x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
        V.toHomeomorph ⟨_, hy⟩ = κ (b₂ (R.toHomeomorph ⟨_, hx⟩))) :
    ∃ k : Fin U'.triangulation.numVertices → Fin V.numVertices, StrictMono k ∧
      (∀ z, k (e' z) = kT z) ∧ (∀ x, k (iR' x) = kR x) ∧
      ∀ (x : stdSimplex ℝ (Fin U'.triangulation.numVertices))
        (hx : (x : Fin U'.triangulation.numVertices → ℝ) ∈
          U'.triangulation.complex.stdRealization),
        ∃ hy : (stdSimplex.map k x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
          V.toHomeomorph ⟨_, hy⟩ = κ (U'.triangulation.toHomeomorph ⟨_, hx⟩) := by
  classical
  have hpart : ∀ (x : stdSimplex ℝ (Fin U'.triangulation.numVertices))
      (hx : (x : Fin U'.triangulation.numVertices → ℝ) ∈ U'.triangulation.complex.stdRealization),
      (∃ (z : stdSimplex ℝ (Fin T'.triangulation.numVertices)) (_ : (z :
          Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization),
          stdSimplex.map e' z = x) ∨
        ∃ (z : stdSimplex ℝ (Fin R.numVertices)) (_ : (z : Fin R.numVertices → ℝ) ∈
          R.complex.stdRealization), stdSimplex.map iR' z = x := fun x hx => by
    rcases hB.exists_eq (U'.triangulation.toHomeomorph ⟨_, hx⟩) with ⟨s, hs⟩ | ⟨w, hw⟩
    · obtain ⟨z, hz, -, h⟩ := exists_map_eq_of_eq _ _ he'.injective he'U he'p hx hs
      exact Or.inl ⟨z, hz, h⟩
    · obtain ⟨z, hz, -, h⟩ := exists_map_eq_of_eq _ _ hiR'.injective hiR'U hiR'p hx hw
      exact Or.inr ⟨z, hz, h⟩
  have hcov : ∀ v, v ∈ range e' ∨ v ∈ range iR' := fun v => by
    obtain ⟨x, hxc⟩ := exists_carrier_eq (Finset.singleton_nonempty v)
    rcases hpart x ((mem_stdRealization_iff _ _).2 (hxc ▸ U'.triangulation.singleton_mem v)) with
      ⟨z, -, h⟩ | ⟨z, -, h⟩ <;> rw [← h] at hxc
    · rw [carrier_map he'.injective] at hxc
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (hxc.ge (Finset.mem_singleton_self v))
      exact Or.inl ⟨u, hu⟩
    · rw [carrier_map hiR'.injective] at hxc
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (hxc.ge (Finset.mem_singleton_self v))
      exact Or.inr ⟨u, hu⟩
  have hcons : ∀ t x, e' t = iR' x → kT t = kR x := fun t x htx => by
    obtain ⟨z, hzc⟩ := exists_carrier_eq (Finset.singleton_nonempty t)
    obtain ⟨z', hz'c⟩ := exists_carrier_eq (Finset.singleton_nonempty x)
    have hz : (z : Fin T'.triangulation.numVertices → ℝ) ∈
        T'.triangulation.complex.stdRealization :=
      (mem_stdRealization_iff _ _).2 (hzc ▸ T'.triangulation.singleton_mem t)
    have hz' : (z' : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization :=
      (mem_stdRealization_iff _ _).2 (hz'c ▸ R.singleton_mem x)
    have heq : stdSimplex.map e' z = stdSimplex.map iR' z' := eq_of_carrier_eq_singleton
      (v := e' t) (by rw [carrier_map he'.injective, hzc, Finset.image_singleton])
      (by rw [carrier_map hiR'.injective, hz'c, Finset.image_singleton, htx])
    obtain ⟨hy, hpy⟩ := hpT z hz
    obtain ⟨hy', hpy'⟩ := hpR z' hz'
    have hu := map_mem_stdRealization (K := T'.triangulation.complex)
      (L := U'.triangulation.complex) he'.injective he'U hz
    have hb : b₁ (T'.triangulation.toHomeomorph ⟨_, hz⟩) = b₂ (R.toHomeomorph ⟨_, hz'⟩) := by
      rw [← he'p z hz hu, ← hiR'p z' hz' (heq ▸ hu)]
      exact congrArg U'.triangulation.toHomeomorph
        (Subtype.ext (congrArg (fun w : stdSimplex ℝ _ => w.1) heq))
    have h := congrArg carrier (eq_of_point_eq V (hpy.trans ((congrArg κ hb).trans hpy'.symm)))
    rw [carrier_map hkT.injective, carrier_map hkR.injective, hzc, hz'c, Finset.image_singleton,
      Finset.image_singleton, Finset.singleton_inj] at h
    exact h
  let k : Fin U'.triangulation.numVertices → Fin V.numVertices := fun v =>
    if h : v ∈ range e' then kT h.choose else kR ((hcov v).resolve_left h).choose
  have hkE : ∀ z, k (e' z) = kT z := fun z => by
    have h : e' z ∈ range e' := ⟨z, rfl⟩
    simp only [k, dif_pos h]
    exact congrArg kT (he'.injective h.choose_spec)
  have hkI : ∀ x, k (iR' x) = kR x := fun x => by
    by_cases h : iR' x ∈ range e'
    · obtain ⟨z, hz⟩ := h
      rw [← hz, hkE]
      exact hcons z x hz
    · simp only [k, dif_neg h]
      exact congrArg kR (hiR'.injective ((hcov (iR' x)).resolve_left h).choose_spec)
  refine ⟨k, fun u v huv => ?_, hkE, hkI, fun x hx => ?_⟩
  · by_cases hu : u ∈ range e'
    · obtain ⟨u, rfl⟩ := hu
      by_cases hv : v ∈ range e'
      · obtain ⟨v, rfl⟩ := hv
        rw [hkE, hkE]
        exact hkT (he'.lt_iff_lt.1 huv)
      · obtain ⟨v, rfl⟩ := (hcov v).resolve_left hv
        exact absurd (huv.trans (hlow' v hv u)) (lt_irrefl _)
    · obtain ⟨u, rfl⟩ := (hcov u).resolve_left hu
      rw [hkI]
      by_cases hv : v ∈ range e'
      · obtain ⟨v, rfl⟩ := hv
        rw [hkE]
        exact hlowV u hu v
      · obtain ⟨v, rfl⟩ := (hcov v).resolve_left hv
        rw [hkI]
        exact hkR (hiR'.lt_iff_lt.1 huv)
  · rcases hpart x hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · obtain ⟨hy, hp⟩ := hpT z hz
      rw [stdSimplex.map_comp_apply, show k ∘ e' = kT from funext hkE]
      exact ⟨hy, hp.trans (congrArg κ (he'p z hz hx).symm)⟩
    · obtain ⟨hy, hp⟩ := hpR z hz
      rw [stdSimplex.map_comp_apply, show k ∘ iR' = kR from funext hkI]
      exact ⟨hy, hp.trans (congrArg κ (hiR'p z hz hx).symm)⟩

variable {j : W.carrier → X.carrier} {j' : (TwoBordism.cylinder l).carrier → X.carrier}
  {U₀ : SurfaceTriangulation reversed A p'}

/-- **The triangulated whiskering ending in a prescribed glued surface.**  Its relative complex
is the partial composite of the triangulated cylinder and of the replacement of `T` by `T'`. -/
theorem exists_whiskered_cobordism_to
    (h : TwoBordism.IsHorizontalGluing W (TwoBordism.cylinder l) X a₁ a₂ b₁ b₂ j j')
    (K : CobordismTriangulation W T T')
    (Z : CobordismTriangulation (TwoBordism.cylinder A) U₀ U) (he : StrictMono e)
    (heU : ∀ s ∈ T.triangulation.faces, s.image e ∈ U.triangulation.faces)
    (hep : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = a₁ (T.triangulation.toHomeomorph ⟨_, hx⟩))
    (hiR : StrictMono iR) (hiRU : ∀ s ∈ R.faces, s.image iR ∈ U.triangulation.faces)
    (hiRp : ∀ (x : stdSimplex ℝ (Fin R.numVertices))
      (hx : (x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization)
      (hy : (stdSimplex.map iR x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = a₂ (R.toHomeomorph ⟨_, hx⟩))
    (hlow : ∀ x, iR x ∉ range e → ∀ z, iR x < e z) (he' : StrictMono e')
    (he'U : ∀ s ∈ T'.triangulation.faces, s.image e' ∈ U'.triangulation.faces)
    (he'p : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e' x : Fin U'.triangulation.numVertices → ℝ) ∈
        U'.triangulation.complex.stdRealization),
      U'.triangulation.toHomeomorph ⟨_, hy⟩ = b₁ (T'.triangulation.toHomeomorph ⟨_, hx⟩))
    (hiR' : StrictMono iR') (hiR'U : ∀ s ∈ R.faces, s.image iR' ∈ U'.triangulation.faces)
    (hiR'p : ∀ (x : stdSimplex ℝ (Fin R.numVertices))
      (hx : (x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization)
      (hy : (stdSimplex.map iR' x : Fin U'.triangulation.numVertices → ℝ) ∈
        U'.triangulation.complex.stdRealization),
      U'.triangulation.toHomeomorph ⟨_, hy⟩ = b₂ (R.toHomeomorph ⟨_, hx⟩))
    (hlow' : ∀ x, iR' x ∉ range e' → ∀ z, iR' x < e' z)
    (hfull : ∀ u : Finset (Fin T.triangulation.numVertices),
      u.image (Z.relative.target ∘ e) ∈ Z.triangulation.faces →
        u.image K.relative.source ∈ K.triangulation.faces → u ∈ T.triangulation.faces) :
    ∃ (K₁ : CobordismTriangulation X U₀ U') (m : ℕ) (M : PreAbstractSimplicialComplex (Fin m))
      (q : Fin U.triangulation.numVertices → Fin m) (q' : Fin U'.triangulation.numVertices → Fin m)
      (g : Fin K.triangulation.numVertices → Fin m)
      (hrep : IsReplacement K.relative U.closure U'.closure M e e' q q' g)
      (f : Fin Z.triangulation.numVertices → Fin K₁.triangulation.numVertices)
      (pM : Fin m → Fin K₁.triangulation.numVertices),
      IsPartialComposite K₁.relative Z.relative hrep f pM ∧
      (∀ x, q (iR x) = q' (iR' x)) ∧
      IsPartSwap T.triangulation.complex.toPreAbstractSimplicialComplex
        {s | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s}
        T'.triangulation.complex.toPreAbstractSimplicialComplex
        {s | T'.triangulation.IsPositiveOrdering (orientBy reversed S'.orientation) s}
        U.triangulation.complex.toPreAbstractSimplicialComplex
        {s | U.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) s}
        U'.triangulation.complex.toPreAbstractSimplicialComplex
        {s | U'.triangulation.IsPositiveOrdering (orientBy reversed B.orientation) s}
        K.triangulation.complex.toPreAbstractSimplicialComplex M e e' K.relative.source
        K.relative.target q q' g := by
  classical
  obtain ⟨V, f, g, hpush, hV, hZK, hKK, hsrc, hT', hU, hlowV⟩ :=
    exists_whiskered_triangulation h K Z he heU hep hfull
  obtain ⟨Ut, m, M, et, q, qt, g', pM, hrep, hswap, hpushU, hg, hptUt⟩ :=
    exists_whiskered_surface h K Z he heU hep hpush hT' hU
  let κ : B.carrier → X.Collapsed := fun b => Quot.mk _ (X.targetCollar (halfLineMk 0, b))
  -- a vertex of `R` off `T'` is off `T`
  have hoff : ∀ x, iR' x ∉ range e' → iR x ∉ range e := by
    rintro x hx ⟨z, hz⟩
    obtain ⟨zt, hzc⟩ := exists_carrier_eq (Finset.singleton_nonempty z)
    obtain ⟨zx, hxc⟩ := exists_carrier_eq (Finset.singleton_nonempty x)
    have hzm : (zt : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization :=
      (mem_stdRealization_iff _ _).2 (hzc ▸ T.triangulation.singleton_mem z)
    have hxm : (zx : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization :=
      (mem_stdRealization_iff _ _).2 (hxc ▸ R.singleton_mem x)
    have heq : stdSimplex.map e zt = stdSimplex.map iR zx := eq_of_carrier_eq_singleton
      (v := e z) (by rw [carrier_map he.injective, hzc, Finset.image_singleton])
      (by rw [carrier_map hiR.injective, hxc, Finset.image_singleton, hz])
    have hum := map_mem_stdRealization (K := T.triangulation.complex)
      (L := U.triangulation.complex) he.injective heU hzm
    have hA' : a₁ (T.triangulation.toHomeomorph ⟨_, hzm⟩) = a₂ (R.toHomeomorph ⟨_, hxm⟩) := by
      rw [← hep zt hzm hum, ← hiRp zx hxm (heq ▸ hum)]
      exact congrArg U.triangulation.toHomeomorph
        (Subtype.ext (congrArg (fun w : stdSimplex ℝ _ => w.1) heq))
    obtain ⟨y, -, hy⟩ := (h.1.eq_iff _ _).1 hA'
    obtain ⟨z', hz'm, -, hzx⟩ := exists_map_eq_of_eq _ _ he'.injective he'U he'p
      (map_mem_stdRealization hiR'.injective hiR'U hxm)
      (((h.2.1.eq_iff _ _).2 ⟨y, rfl, hy⟩).trans (hiR'p zx hxm _).symm)
    have hc := congrArg carrier hzx
    rw [carrier_map he'.injective, carrier_map hiR'.injective, hxc, Finset.image_singleton] at hc
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (hc.ge (Finset.mem_singleton_self _))
    exact hx ⟨u, hu⟩
  obtain ⟨k, hk, hkE, hkI, hpk⟩ := exists_vertex_map (V := V) (κ := κ)
    (kT := g ∘ K.relative.target) (kR := f ∘ Z.relative.target ∘ iR) h.2.1 he' he'U he'p hiR'
    hiR'U hiR'p hlow'
    (hpush.strictMono_inr.comp K.relative.target_strictMono)
    (hpush.strictMono_inl.comp (Z.relative.target_strictMono.comp hiR))
    (fun x hx z => hlowV _ _ fun z => Z.relative.target_strictMono (hlow x (hoff x hx) z))
    hT' fun x hx => by
      have hxU := map_mem_stdRealization (K := R.complex) (L := U.triangulation.complex)
        hiR.injective hiRU hx
      obtain ⟨hy, hp⟩ := hU _ hxU _ (hiRp x hx hxU)
      have heq : (stdSimplex.map (f ∘ Z.relative.target) (stdSimplex.map iR x) :
            Fin V.numVertices → ℝ) = stdSimplex.map (f ∘ Z.relative.target ∘ iR) x :=
        congrArg (fun w : stdSimplex ℝ (Fin V.numVertices) => (w : Fin V.numVertices → ℝ))
          (stdSimplex.map_comp_apply iR (f ∘ Z.relative.target) x)
      exact ⟨heq ▸ hy, (congrArg V.toHomeomorph (Subtype.ext heq.symm)).trans hp⟩
  have hkt : Injective (pM ∘ qt) :=
    (hpushU.strictMono_inr.comp hrep.target_pushout.strictMono_inl).injective
  have hκ : Injective κ := injective_mk_targetCollar X
  have hkfaces : ∀ a ∈ U'.triangulation.faces, a.image k ∈ V.faces := fun a ha => by
    obtain ⟨x, hxc⟩ := exists_carrier_eq (U'.triangulation.nonempty_of_mem a ha)
    obtain ⟨hy, -⟩ := hpk x ((mem_stdRealization_iff _ _).2 (hxc ▸ ha))
    rw [← hxc, ← carrier_map hk.injective]
    exact (mem_stdRealization_iff _ _).1 hy
  -- the prescribed surface and the one of the whiskering have the same simplices in `V`
  have hsame : ∀ r : Finset (Fin V.numVertices),
      (∃ a ∈ U'.triangulation.faces, a.image k = r) ↔
        ∃ a ∈ Ut.triangulation.faces, a.image (pM ∘ qt) = r := by
    intro r
    constructor <;> rintro ⟨a, ha, rfl⟩
    · obtain ⟨x, hxc⟩ := exists_carrier_eq (U'.triangulation.nonempty_of_mem a ha)
      have hx := (mem_stdRealization_iff U'.triangulation.complex x).2 (hxc ▸ ha)
      obtain ⟨hy, hp⟩ := hpk x hx
      obtain ⟨⟨z, hz⟩, hzq⟩ := Ut.triangulation.toHomeomorph.surjective
        (U'.triangulation.toHomeomorph ⟨_, hx⟩)
      let z' : stdSimplex ℝ (Fin Ut.triangulation.numVertices) :=
        ⟨z, Ut.triangulation.complex.realization_subset_stdSimplex hz⟩
      obtain ⟨hy', hp'⟩ := hptUt z' hz
      refine ⟨carrier z', (mem_stdRealization_iff Ut.triangulation.complex z').1 hz, ?_⟩
      rw [← hxc, ← carrier_map hkt, ← carrier_map hk.injective]
      exact congrArg carrier (eq_of_point_eq V (hp'.trans ((congrArg κ hzq).trans hp.symm)))
    · obtain ⟨x, hxc⟩ := exists_carrier_eq (Ut.triangulation.nonempty_of_mem a ha)
      have hx := (mem_stdRealization_iff Ut.triangulation.complex x).2 (hxc ▸ ha)
      obtain ⟨hy, hp⟩ := hptUt x hx
      obtain ⟨⟨z, hz⟩, hzq⟩ := U'.triangulation.toHomeomorph.surjective
        (Ut.triangulation.toHomeomorph ⟨_, hx⟩)
      let z' : stdSimplex ℝ (Fin U'.triangulation.numVertices) :=
        ⟨z, U'.triangulation.complex.realization_subset_stdSimplex hz⟩
      obtain ⟨hy', hp'⟩ := hpk z' hz
      refine ⟨carrier z', (mem_stdRealization_iff U'.triangulation.complex z').1 hz, ?_⟩
      rw [← hxc, ← carrier_map hkt, ← carrier_map hk.injective]
      exact congrArg carrier (eq_of_point_eq V (hp'.trans ((congrArg κ hzq).trans hp.symm)))
  have hvert : ∀ v, ∃ w, pM (qt w) = k v := fun v => by
    obtain ⟨a, -, ha⟩ := (hsame {k v}).1
      ⟨{v}, U'.triangulation.singleton_mem v, Finset.image_singleton _ _⟩
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (ha.ge (Finset.mem_singleton_self _))
    exact ⟨w, hw⟩
  choose φ hφ using hvert
  have hφm : StrictMono φ := fun u v huv => by
    refine (hpushU.strictMono_inr.comp hrep.target_pushout.strictMono_inl).lt_iff_lt.1 ?_
    show pM (qt (φ u)) < pM (qt (φ v))
    rw [hφ, hφ]
    exact hk huv
  have hφs : Surjective φ := fun w => by
    obtain ⟨a, -, ha⟩ := (hsame {pM (qt w)}).2
      ⟨{w}, Ut.triangulation.singleton_mem w, Finset.image_singleton _ _⟩
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (ha.ge (Finset.mem_singleton_self _))
    exact ⟨v, hkt ((hφ v).trans hv)⟩
  have hφf : ∀ s, s ∈ U'.triangulation.faces ↔ s.image φ ∈ Ut.triangulation.faces := fun s => by
    have hcomp : (s.image φ).image (pM ∘ qt) = s.image k := by
      rw [Finset.image_image]
      exact Finset.image_congr fun v _ => hφ v
    constructor <;> intro hs
    · obtain ⟨a, ha, hak⟩ := (hsame _).1 ⟨s, hs, rfl⟩
      exact Finset.image_injective hkt (hak.trans hcomp.symm) ▸ ha
    · obtain ⟨a, ha, hak⟩ := (hsame _).2 ⟨_, hs, hcomp⟩
      exact Finset.image_injective hk.injective hak ▸ ha
  have hφe : ∀ z, φ (e' z) = et z := fun z => hkt <| by
    show pM (qt (φ (e' z))) = pM (qt (et z))
    rw [hφ, hkE, hrep.target_pushout.comp_eq, hg]
    rfl
  -- the triangulated cobordism
  have hsm : StrictMono (f ∘ Z.relative.source) :=
    hpush.strictMono_inl.comp Z.relative.source_strictMono
  have hsimg : ∀ a ∈ U₀.triangulation.faces, a.image (f ∘ Z.relative.source) ∈ V.faces :=
    fun a ha => by
      rw [← Finset.image_image]
      exact hpush.image_inl_mem _ (Z.relative.image_source_mem a ha)
  obtain ⟨R₁, hR₁, hR₁'⟩ := exists_relativeComplex_of_points X (T := U₀) (T' := U') V hV
    (f ∘ Z.relative.source) k hsm hk hsimg hkfaces
    (fun x hx hy => (hsrc x hx).choose_spec.trans (by rw [zero_eq_halfLineMk]))
    (fun x hx hy => (hpk x hx).choose_spec.trans (by rw [zero_eq_halfLineMk]))
  let K₁ : CobordismTriangulation X U₀ U' := ⟨V, R₁,
    fun x hx hy => by
      refine Eq.trans ?_ ((hsrc x hx).choose_spec.trans (by rw [zero_eq_halfLineMk]))
      exact congrArg V.toHomeomorph (Subtype.ext (by simp only [hR₁])),
    fun x hx hy => by
      refine Eq.trans ?_ ((hpk x hx).choose_spec.trans (by rw [zero_eq_halfLineMk]))
      exact congrArg V.toHomeomorph (Subtype.ext (by simp only [hR₁']))⟩
  have hq : ∀ x, pM (q x) = f (Z.relative.target x) := fun x => (hpushU.comp_eq x).symm
  have hrep' : IsReplacement K.relative U.closure U'.closure M e e' q (qt ∘ φ) g' :=
    { source_pushout := hrep.source_pushout
      target_pushout := hrep.target_pushout.of_strictMono_inl hφm hφs hφf hφe
      disc_sides := fun i => by
        refine List.map_injective_iff.2
          (hpushU.strictMono_inr.injective.prodMap hpushU.strictMono_inr.injective) ?_
        have h₁ := congrArg (List.map (Prod.map f f)) (Z.relative.disc_sides i)
        have h₂ := R₁.disc_sides i
        simp only [List.map_map, hR₁, hR₁'] at h₁ h₂ ⊢
        refine Eq.trans ?_ (h₁.symm.trans (h₂.trans ?_))
        · exact List.map_congr_left fun d _ => Prod.ext (hq _) (hq _)
        · exact List.map_congr_left fun d _ => Prod.ext (hφ _).symm (hφ _).symm }
  refine ⟨K₁, m, M, q, qt ∘ φ, g', hrep', f, pM,
    { replacement := hrep'
      pushout := hpushU
      source_eq := fun x => congrFun hR₁ x
      target_eq := fun x => (congrFun hR₁' x).trans (hφ x).symm
      orientation_left := fun σ => hZK σ.toFun σ.toFun_injective
        (σ.image_toFun ▸ σ.verts_mem)
      orientation_right := fun σ => by
        rw [show pM ∘ g' = g from funext hg]
        exact hKK σ.toFun σ.toFun_injective (σ.image_toFun ▸ σ.verts_mem) },
    fun x => hpushU.strictMono_inr.injective ((hq _).trans ((hφ _).trans (hkI x)).symm),
    hswap.of_strictMono_inl hφm hφs hφf hφe fun a b c => ?_⟩
  -- the orientations at the same points
  have hφp : ∀ (x : stdSimplex ℝ (Fin U'.triangulation.numVertices))
      (hx : (x : Fin U'.triangulation.numVertices → ℝ) ∈ U'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ x : Fin Ut.triangulation.numVertices → ℝ) ∈
        Ut.triangulation.complex.stdRealization),
      Ut.triangulation.toHomeomorph ⟨_, hy⟩ = U'.triangulation.toHomeomorph ⟨_, hx⟩ :=
    fun x hx hy => hκ <| by
      obtain ⟨hy₁, h₁⟩ := hptUt _ hy
      obtain ⟨hy₂, h₂⟩ := hpk x hx
      refine h₁.symm.trans (Eq.trans ?_ h₂)
      refine congrArg V.toHomeomorph (Subtype.ext ?_)
      refine congrArg (fun w : stdSimplex ℝ (Fin V.numVertices) => w.1)
        ((stdSimplex.map_comp_apply φ (pM ∘ qt) x).trans ?_)
      rw [show (pM ∘ qt) ∘ φ = k from funext hφ]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin Ut.triangulation.numVertices → Fin U'.triangulation.numVertices,
      ∀ w, φ (ψ w) = w := ⟨fun w => (hφs w).choose, fun w => (hφs w).choose_spec⟩
  have hψi : Injective ψ := fun u v huv => by rw [← hψ u, huv, hψ]
  have hψf : ∀ s ∈ Ut.triangulation.faces, s.image ψ ∈ U'.triangulation.faces := fun s hs => by
    rw [hφf, Finset.image_image]
    exact (Finset.image_congr fun w _ => hψ w).trans Finset.image_id ▸ hs
  have hvec : ∀ {α β : Type} (F : α → β) (x y z : α), F ∘ ![x, y, z] = ![F x, F y, F z] :=
    fun F x y z => funext fun i => by fin_cases i <;> rfl
  refine ⟨fun hp => hvec φ a b c ▸
    isPositiveOrdering_of_points hφm.injective (fun s hs => (hφf s).1 hs) hφp hp, fun hp => ?_⟩
  have hinv : ∀ v, ψ (φ v) = v := fun v => hφm.injective (hψ _)
  have := isPositiveOrdering_of_points hψi hψf (fun x hx hy => ?_) hp
  · rwa [hvec ψ, hinv, hinv, hinv] at this
  · have hxx : stdSimplex.map φ (stdSimplex.map ψ x) = x := by
      rw [stdSimplex.map_comp_apply, show φ ∘ ψ = id from funext hψ]
      exact stdSimplex.map_id_apply x
    refine (hφp _ hy (by rw [hxx]; exact hx)).symm.trans ?_
    exact congrArg Ut.triangulation.toHomeomorph
      (Subtype.ext (congrArg (fun w : stdSimplex ℝ _ => w.1) hxx))

end ShortProofs.TuraevViroExtended
