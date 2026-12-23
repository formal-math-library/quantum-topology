/-
Squares between splittings of families of singular manifolds.
-/
import Canon.Lemmas.Topology.Conical.Splitting.Category

/-!
# Squares between splittings

A square between two splittings is given by its simplex between the sources: the one between the
targets is then unique, and it exists when families of open embeddings with disjoint images
assemble and factor through open embeddings.  It is also given by its simplex between the targets
and by its simplices between the discarded members.  A simplex between the targets comes from a
square when it respects the pieces, a property that does not depend on the parameter, so that it
is the same for a simplex and for each of its restrictions.

## Main definitions and results

* `Topology.SnglrFam.HasFactors`: families of open embeddings factor through open embeddings.
* `Topology.SnglrFam.Splitting.isSquare_iff`: squares in terms of points.
* `Topology.SnglrFam.Splitting.exists_isSquare_of_src`,
  `Topology.SnglrFam.Splitting.exists_isSquare_of_tgt`.
* `Topology.SnglrFam.Splitting.Respects` with `respects_map_iff` and `Respects.of_sComp`.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set MonoidalCategory

noncomputable section

namespace Topology.SnglrFam

open ConicallySmoothStratifiedSpace

/-- A family of maps whose composite with an open embedding is a family of open embeddings is
one itself. -/
def HasFactors : Prop :=
  ∀ (W X Y : ConicallySmoothStratifiedSpace) (u : (embeddingSpace X Y) _⦋0⦌)
    (d : SimplexCategoryᵒᵖ) (f : (embeddingSpace W Y).obj d)
    (g : (Fin d.unop.len → ℝ) × W.carrier → X.carrier),
    (∀ z, u.1 (vertexParam, g z) = f.1 z) → IsOpenEmbeddingFamily (Fin d.unop.len → ℝ) g

/-! ### Simplices of morphisms over the identity of the index set -/

/-- The map of a member by a composite of simplices. -/
theorem map_sComp_apply {X Y Z : SnglrFam} {d : SimplexCategoryᵒᵖ} (f : (sHom X Y).obj d)
    (g : (sHom Y Z).obj d) {i : Fin X.card} {j : Fin Y.card} {k : Fin Z.card}
    (e : HomSimplex.index (CoherentNerve.sComp f g) i = some k)
    (hij : HomSimplex.index f i = some j) (hjk : HomSimplex.index g j = some k)
    (z : (Fin d.unop.len → ℝ) × (X.mem i).space.carrier) :
    (HomSimplex.map (CoherentNerve.sComp f g) i k e).1 z =
      (HomSimplex.map g j k hjk).1 (z.1, (HomSimplex.map f i j hij).1 z) := by
  refine (congrFun (congrArg Subtype.val (compMap_eq (f : HomSimplex X Y d)
    (g : HomSimplex Y Z d) (i := i) (j := j) (l := k) e hij hjk)) z).trans ?_
  rfl

/-- The map of a member by a constant simplex. -/
theorem map_constSimplex_apply {X Y : SnglrFam} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    {i : Fin X.card} {j : Fin Y.card}
    (e : HomSimplex.index (CoherentNerve.constSimplex f d) i = some j)
    (e' : f.index i = some j) (z : (Fin d.unop.len → ℝ) × (X.mem i).space.carrier) :
    (HomSimplex.map (CoherentNerve.constSimplex f d) i j e).1 z =
      (f.map i j e').1 (vertexParam, z.2) := by
  generalize hc : CoherentNerve.constSimplex f d = c at e
  rw [constSimplex_eq] at hc
  subst hc
  exact congrArg (fun t => (f.map i j e').1 (t, z.2)) (Subsingleton.elim _ _)

/-- Equal simplices of morphisms have equal maps of members. -/
theorem map_simplex_congr {X Y : SnglrFam} {d : SimplexCategoryᵒᵖ} {f g : (sHom X Y).obj d}
    (h : f = g) {i : Fin X.card} {l : Fin Y.card} (e : HomSimplex.index f i = some l)
    (e' : HomSimplex.index g i = some l) : HomSimplex.map f i l e = HomSimplex.map g i l e' := by
  subst h
  rfl


section Diagonal

variable {m : ℕ} {M N P : Fin m → SnglrInfty} {d : SimplexCategoryᵒᵖ}

/-- The map of a member by a simplex of morphisms over the identity. -/
abbrev diagMap (g : (sHom (ofFn M) (ofFn N)).obj d)
    (hg : HomSimplex.index g = some) (j : Fin m) :
    (embeddingSpace (M j).space (N j).space).obj d :=
  HomSimplex.map g j j (congrFun hg j)

/-- A simplex of morphisms over the identity is given by the maps of the members. -/
theorem diag_ext {g g' : (sHom (ofFn M) (ofFn N)).obj d}
    (hg : HomSimplex.index g = some) (hg' : HomSimplex.index g' = some)
    (h : ∀ j z, (diagMap g hg j).1 z = (diagMap g' hg' j).1 z) : g = g' :=
  HomSimplex.ext' (hg.trans hg'.symm) fun i j e _ => by
    obtain rfl : i = j := Option.some_injective _ ((congrFun hg i).symm.trans e)
    exact Subtype.ext (funext (h i))

/-- The simplex of morphisms over the identity with given maps of the members. -/
def diagSimplex (f : ∀ j, (embeddingSpace (M j).space (N j).space).obj d) :
    (sHom (ofFn M) (ofFn N)).obj d :=
  (⟨⟨some, fun i _ h => (Option.some_injective _ h) ▸ f i⟩,
    fun _ _ _ h h' hne _ => absurd (Option.some_injective _ (h.trans h'.symm)) hne⟩ :
      HomSimplex (ofFn M) (ofFn N) d)

@[simp] theorem index_diagSimplex (f : ∀ j, (embeddingSpace (M j).space (N j).space).obj d) :
    HomSimplex.index (diagSimplex f) = some :=
  rfl

@[simp] theorem diagMap_diagSimplex (f : ∀ j, (embeddingSpace (M j).space (N j).space).obj d)
    (j : Fin m) : diagMap (diagSimplex f) rfl j = f j :=
  rfl

/-- The composite of simplices over the identity lies over the identity. -/
theorem index_sComp_diag {g : (sHom (ofFn M) (ofFn N)).obj d}
    {g' : (sHom (ofFn N) (ofFn P)).obj d}
    (hg : HomSimplex.index g = some) (hg' : HomSimplex.index g' = some) :
    HomSimplex.index (CoherentNerve.sComp g g') = some :=
  funext fun i => by rw [index_sComp, hg, hg', Option.bind_some]

/-- The maps of the members of a composite over the identity. -/
theorem diagMap_sComp {g : (sHom (ofFn M) (ofFn N)).obj d}
    {g' : (sHom (ofFn N) (ofFn P)).obj d}
    (hg : HomSimplex.index g = some) (hg' : HomSimplex.index g' = some) (j : Fin m)
    (t : Fin d.unop.len → ℝ) (x : (M j).space.carrier) :
    (diagMap (CoherentNerve.sComp g g') (index_sComp_diag hg hg') j).1 (t, x) =
      (diagMap g' hg' j).1 (t, (diagMap g hg j).1 (t, x)) := by
  exact map_sComp_apply g g' _ (congrFun hg j) (congrFun hg' j) (t, x)

end Diagonal

namespace Splitting

variable {n l : ℕ} {α : Fin n → Option (Fin l)} (s : Splitting α)

/-- The map of indices of a splitting. -/
theorem index_eq (i : Fin n) : s.hom.index i = α i :=
  congrFun s.index_hom i

/-- The embedding of a member of the source. -/
def incl (i : Fin n) (j : Fin l) (h : α i = some j) : (embeddingSpace (s.src i).space
    (s.tgt j).space) _⦋0⦌ :=
  s.hom.map i j ((s.index_eq i).trans h)

/-- The embedding of a member as a map. -/
abbrev inclMap (i : Fin n) (j : Fin l) (h : α i = some j) (x : (s.src i).space.carrier) :
    (s.tgt j).space.carrier :=
  (s.incl i j h).1 (vertexParam, x)

theorem inclMap_injective (i : Fin n) (j : Fin l) (h : α i = some j) :
    Function.Injective (s.inclMap i j h) := fun x y hxy =>
  congrArg Prod.snd ((s.incl i j h).2.1.injective (a₁ := (vertexParam, x)) (a₂ := (vertexParam, y))
    (Prod.ext rfl hxy))

/-- The embedding of a member is open. -/
theorem isOpen_range_inclMap (i : Fin n) (j : Fin l) (h : α i = some j) :
    IsOpen (range (s.inclMap i j h)) := by
  have e : range (s.inclMap i j h) = (fun y => (vertexParam, y)) ⁻¹'
      range (fun z => (z.1, (s.incl i j h).1 z)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(vertexParam, x), rfl⟩
    · rintro ⟨⟨t, x⟩, hx⟩
      obtain rfl : t = vertexParam := Subsingleton.elim _ _
      exact ⟨x, congrArg Prod.snd hx⟩
  rw [e]
  exact (s.incl i j h).2.1.isOpen_range.preimage (continuous_const.prodMk continuous_id)

/-- Different members have disjoint images. -/
theorem eq_of_inclMap_eq {i i' : Fin n} {j : Fin l} {h : α i = some j} {h' : α i' = some j}
    {x : (s.src i).space.carrier} {x' : (s.src i').space.carrier}
    (e : s.inclMap i j h x = s.inclMap i' j h' x') : i = i' := by
  by_contra hne
  exact disjoint_left.1 (HomSimplex.disjoint s.hom i i' j ((s.index_eq i).trans h)
    ((s.index_eq i').trans h') hne vertexParam) ⟨x, e⟩ ⟨x', rfl⟩

/-- The images of the members cover. -/
theorem exists_inclMap_eq {j : Fin l} (y : (s.tgt j).space.carrier) :
    ∃ (i : Fin n) (h : α i = some j) (x : (s.src i).space.carrier), s.inclMap i j h x = y := by
  obtain ⟨i, h, x, hx⟩ := s.exists_eq j y
  exact ⟨i, (s.index_eq i).symm.trans h, x, hx⟩

variable {s} {s' s'' : Splitting α} {d : SimplexCategoryᵒᵖ}

/-- A square in terms of points: over the identities, it commutes with the embeddings. -/
theorem isSquare_iff {h : (sHom s.srcFam s'.srcFam).obj d} {g : (sHom s.tgtFam s'.tgtFam).obj d} :
    IsSquare s s' (h, g) ↔
      ∃ (hh : HomSimplex.index h = some) (hg : HomSimplex.index g = some),
        ∀ (i : Fin n) (j : Fin l) (e : α i = some j) (t : Fin d.unop.len → ℝ)
          (x : (s.src i).space.carrier),
          (diagMap g hg j).1 (t, s.inclMap i j e x) =
            s'.inclMap i j e ((diagMap h hh i).1 (t, x)) := by
  have hA : ∀ u : Splitting α, HomSimplex.index (CoherentNerve.constSimplex u.hom d) = α := by
    intro u
    rw [constSimplex_eq]
    exact u.index_hom
  constructor
  · rintro ⟨hh, hg, hcomm⟩
    refine ⟨hh, hg, fun i j e t x => ?_⟩
    have hi₁ : HomSimplex.index (CoherentNerve.sComp (CoherentNerve.constSimplex s.hom d) g) i =
        some j := by rw [index_sComp, hA, e, Option.bind_some, hg]
    have hi₂ : HomSimplex.index (CoherentNerve.sComp h (CoherentNerve.constSimplex s'.hom d)) i =
        some j := by rw [index_sComp, hh, Option.bind_some, hA, e]
    have := congrFun (congrArg Subtype.val (map_simplex_congr hcomm hi₁ hi₂)) (t, x)
    rw [map_sComp_apply _ _ hi₁ ((congrFun (hA s) i).trans e) (congrFun hg j),
      map_sComp_apply _ _ hi₂ (congrFun hh i) ((congrFun (hA s') i).trans e),
      map_constSimplex_apply s.hom d _ ((s.index_eq i).trans e),
      map_constSimplex_apply s'.hom d _ ((s'.index_eq i).trans e)] at this
    exact this
  · rintro ⟨hh, hg, hpt⟩
    refine ⟨hh, hg, HomSimplex.ext' (funext fun i => ?_) fun i j e₁ e₂ =>
      Subtype.ext (funext fun z => ?_)⟩
    · change HomSimplex.index (CoherentNerve.sComp (CoherentNerve.constSimplex s.hom d) g) i =
        HomSimplex.index (CoherentNerve.sComp h (CoherentNerve.constSimplex s'.hom d)) i
      rw [index_sComp, index_sComp, hA, hh, hg, hA, Option.bind_fun_some, Option.bind_some]
    · have e : α i = some j := by
        have h₂ : HomSimplex.index
            (CoherentNerve.sComp h (CoherentNerve.constSimplex s'.hom d)) i = some j := e₂
        rwa [index_sComp, hh, Option.bind_some, hA] at h₂
      change (HomSimplex.map (CoherentNerve.sComp (CoherentNerve.constSimplex s.hom d) g) i j
          e₁).1 z =
        (HomSimplex.map (CoherentNerve.sComp h (CoherentNerve.constSimplex s'.hom d)) i j e₂).1 z
      rw [map_sComp_apply _ _ e₁ ((congrFun (hA s) i).trans e) (congrFun hg j),
        map_sComp_apply _ _ e₂ (congrFun hh i) ((congrFun (hA s') i).trans e),
        map_constSimplex_apply s.hom d _ ((s.index_eq i).trans e),
        map_constSimplex_apply s'.hom d _ ((s'.index_eq i).trans e)]
      exact hpt i j e z.1 z.2

/-- A square commutes with the embeddings. -/
theorem Square.comm (p : Square s s' d) {i : Fin n} {j : Fin l} (e : α i = some j)
    (t : Fin d.unop.len → ℝ) (x : (s.src i).space.carrier) :
    (diagMap p.1.2 p.2.2.1 j).1 (t, s.inclMap i j e x) =
      s'.inclMap i j e ((diagMap p.1.1 p.2.1 i).1 (t, x)) := by
  obtain ⟨hh, hg, h⟩ := isSquare_iff.1 p.2
  exact h i j e t x

/-- A square is given by its simplex between the sources. -/
theorem Square.ext_src {p q : Square s s' d} (h : p.1.1 = q.1.1) : p = q := by
  refine Subtype.ext (Prod.ext h (diag_ext p.2.2.1 q.2.2.1 fun j z => ?_))
  obtain ⟨t, y⟩ := z
  obtain ⟨i, e, x, rfl⟩ := s.exists_inclMap_eq y
  rw [p.comm e t x, q.comm e t x]
  refine congrArg (fun w => s'.inclMap i j e w) ?_
  exact congrFun (congrArg Subtype.val (map_simplex_congr h _ _)) (t, x)

/-- A square is given by its simplex between the targets and its maps of discarded members. -/
theorem Square.ext_tgt {p q : Square s s' d} (h : p.1.2 = q.1.2)
    (h' : ∀ i, α i = none → diagMap p.1.1 p.2.1 i = diagMap q.1.1 q.2.1 i) : p = q := by
  refine Subtype.ext (Prod.ext (diag_ext p.2.1 q.2.1 fun i z => ?_) h)
  rcases e : α i with _ | j
  · exact congrFun (congrArg Subtype.val (h' i e)) z
  · obtain ⟨t, x⟩ := z
    refine s'.inclMap_injective i j e ?_
    rw [← p.comm e t x, ← q.comm e t x]
    exact congrFun (congrArg Subtype.val (map_simplex_congr h _ _)) (t, s.inclMap i j e x)

/-- A simplex between the sources over the identity extends to a square, when families of open
embeddings assemble and factor. -/
theorem exists_isSquare_of_src (hcop : HasCopairs) (hfac : HasFactors)
    (h : (sHom s.srcFam s'.srcFam).obj d) (hh : HomSimplex.index h = some) :
    ∃ g, IsSquare s s' (h, g) := by
  -- the inclusions assemble to an isomorphism from the disjoint union
  let U : Fin l → ConicallySmoothStratifiedSpace :=
    fun j => ConicallySmoothStratifiedSpace.disjointUnion (fibreMem s.srcFam α j)
  have hφ : ∀ j, IsOpenEmbeddingFamily (X := U j) (Y := (s.tgt j).space) (Fin 0 → ℝ)
      (copair (fibreMem s.srcFam α j) fun i z => (s.incl i.1 j i.2).1 z) := fun j =>
    hcop _ _ 0 _ (fun i => (s.incl i.1 j i.2).2) fun i i' hne t => disjoint_left.2 fun _ hx hy =>
      disjoint_left.1 (HomSimplex.disjoint s.hom i.1 i'.1 j ((s.index_eq i.1).trans i.2)
        ((s.index_eq i'.1).trans i'.2) (fun e => hne (Subtype.ext e)) t) hx hy
  let φ : ∀ j, (embeddingSpace (U j) (s.tgt j).space) _⦋0⦌ := fun j => ⟨_, hφ j⟩
  have hsurj : ∀ j (y : (s.tgt j).space.carrier), ∃ w, (φ j).1 (vertexParam, w) = y := by
    intro j y
    obtain ⟨i, e, x, hx⟩ := s.exists_inclMap_eq y
    exact ⟨pointMk (fibreMem s.srcFam α j) ⟨i, e⟩ x, hx⟩
  choose ψ₀ hψ₀ using hsurj
  have hψ : ∀ j, IsOpenEmbeddingFamily (X := (s.tgt j).space) (Y := U j)
      (Fin d.unop.len → ℝ) fun z => ψ₀ j z.2 := fun j =>
    hfac _ _ _ (φ j) d ⟨fun z => z.2, isOpenEmbeddingFamily_id⟩ _ fun z => hψ₀ j z.2
  -- the simplices out of the summands
  have hmem : ∀ (i : Fin n) (j : Fin l), α i = some j →
      (HomSimplex.index (CoherentNerve.sComp h (CoherentNerve.constSimplex s'.hom d))) i =
        some j := fun i j e => by
    rw [index_sComp, hh, Option.bind_some, constSimplex_eq]
    exact (s'.index_eq i).trans e
  let w := CoherentNerve.sComp h (CoherentNerve.constSimplex s'.hom d)
  let part : ∀ j (i : {i : Fin n // α i = some j}),
      (Fin d.unop.len → ℝ) × (fibreMem s.srcFam α j i).carrier → (s'.tgt j).space.carrier :=
    fun j i => (HomSimplex.map w i.1 j (hmem i.1 j i.2)).1
  have hc : ∀ j, IsOpenEmbeddingFamily (X := U j) (Y := (s'.tgt j).space)
      (Fin d.unop.len → ℝ) (copair (fibreMem s.srcFam α j) (part j)) := fun j =>
    hcop _ _ _ _ (fun i => (HomSimplex.map w i.1 j (hmem i.1 j i.2)).2) fun i i' hne t =>
      HomSimplex.disjoint w i.1 i'.1 j (hmem i.1 j i.2) (hmem i'.1 j i'.2)
        (fun e => hne (Subtype.ext e)) t
  let g : ∀ j, (embeddingSpace (s.tgt j).space (s'.tgt j).space).obj d :=
    fun j => ⟨_, (hc j).comp (hψ j)⟩
  refine ⟨diagSimplex g, isSquare_iff.2 ⟨hh, rfl, fun i j e t x => ?_⟩⟩
  have he : ψ₀ j (s.inclMap i j e x) = pointMk (fibreMem s.srcFam α j) ⟨i, e⟩ x :=
    congrArg Prod.snd ((hφ j).1.injective (a₁ := (vertexParam, ψ₀ j (s.inclMap i j e x)))
      (a₂ := (vertexParam, pointMk (fibreMem s.srcFam α j) ⟨i, e⟩ x))
      (Prod.ext rfl (hψ₀ j (s.inclMap i j e x))))
  change copair (fibreMem s.srcFam α j) (part j) (t, ψ₀ j (s.inclMap i j e x)) = _
  rw [he]
  change (HomSimplex.map w i j (hmem i j e)).1 (t, x) = _
  exact (map_sComp_apply h _ (hmem i j e) (congrFun hh i)
      (by rw [constSimplex_eq]; exact (s'.index_eq i).trans e) (t, x)).trans
    (map_constSimplex_apply s'.hom d _ ((s'.index_eq i).trans e) _)

variable (s s') in
/-- A simplex between the targets respects the pieces at a parameter. -/
def RespectsAt (g : (sHom s.tgtFam s'.tgtFam).obj d) (hg : HomSimplex.index g = some)
    (t : Fin d.unop.len → ℝ) : Prop :=
  ∀ (i : Fin n) (j : Fin l) (e : α i = some j) (x : (s.src i).space.carrier),
    (diagMap g hg j).1 (t, s.inclMap i j e x) ∈ range (s'.inclMap i j e)

variable (s s') in
/-- A simplex between the targets respects the pieces. -/
def Respects (g : (sHom s.tgtFam s'.tgtFam).obj d) (hg : HomSimplex.index g = some) : Prop :=
  ∀ t, RespectsAt s s' g hg t

/-- Respecting the pieces does not depend on the parameter. -/
theorem RespectsAt.respects {g : (sHom s.tgtFam s'.tgtFam).obj d}
    {hg : HomSimplex.index g = some} {t₀ : Fin d.unop.len → ℝ}
    (h : RespectsAt s s' g hg t₀) : Respects s s' g hg := by
  intro t i j e x
  have hc : Continuous fun t => (diagMap g hg j).1 (t, s.inclMap i j e x) :=
    (continuous_snd.comp (diagMap g hg j).2.1.continuous).comp
      (continuous_id.prodMk continuous_const)
  let S := (fun t => (diagMap g hg j).1 (t, s.inclMap i j e x)) ⁻¹' range (s'.inclMap i j e)
  have hS : IsClopen S := by
    refine ⟨⟨?_⟩, (s'.isOpen_range_inclMap i j e).preimage hc⟩
    have hcompl : Sᶜ = ⋃ (k : {k : Fin n // α k = some j ∧ k ≠ i}),
        (fun t => (diagMap g hg j).1 (t, s.inclMap i j e x)) ⁻¹'
          range (s'.inclMap k.1 j k.2.1) := by
      ext t'
      constructor
      · intro ht'
        obtain ⟨k, ek, y, hy⟩ := s'.exists_inclMap_eq ((diagMap g hg j).1 (t', s.inclMap i j e x))
        refine mem_iUnion.2 ⟨⟨k, ek, fun hk => ?_⟩, y, hy⟩
        subst hk
        exact ht' ⟨y, hy⟩
      · intro ht' hin
        obtain ⟨k, y, hy⟩ := mem_iUnion.1 ht'
        obtain ⟨y', hy'⟩ := hin
        exact k.2.2 (s'.eq_of_inclMap_eq (hy.trans hy'.symm))
    rw [hcompl]
    exact isOpen_iUnion fun k => (s'.isOpen_range_inclMap k.1 j k.2.1).preimage hc
  exact (hS.eq_univ ⟨t₀, h i j e x⟩).ge (mem_univ t)

/-- A simplex respects the pieces as soon as one of its restrictions does. -/
theorem respects_map_iff {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {g : (sHom s.tgtFam s'.tgtFam).obj d} (hg : HomSimplex.index g = some) :
    Respects s s' ((sHom s.tgtFam s'.tgtFam).map θ g) hg ↔ Respects s s' g hg := by
  refine ⟨fun h => RespectsAt.respects
    (t₀ := simplexMap (⇑θ.unop.toOrderHom) 0) fun i j e x => h 0 i j e x, fun h t i j e x => ?_⟩
  exact h (simplexMap (⇑θ.unop.toOrderHom) t) i j e x

/-- The target of a square respects the pieces. -/
theorem Square.respects (p : Square s s' d) : Respects s s' p.1.2 p.2.2.1 :=
  fun t _ _ e x => ⟨_, (p.comm e t x).symm⟩

/-- If a simplex and its composite with a second one that respects the pieces do so, so does
the first. -/
theorem Respects.of_sComp {g : (sHom s.tgtFam s'.tgtFam).obj d}
    {g' : (sHom s'.tgtFam s''.tgtFam).obj d} {hg : HomSimplex.index g = some}
    {hg' : HomSimplex.index g' = some} (h' : Respects s' s'' g' hg')
    (hgg' : Respects s s'' (CoherentNerve.sComp g g') (index_sComp_diag hg hg')) :
    Respects s s' g hg := by
  intro t i j e x
  obtain ⟨k, ek, y, hy⟩ := s'.exists_inclMap_eq ((diagMap g hg j).1 (t, s.inclMap i j e x))
  obtain ⟨z, hz⟩ := h' t k j ek y
  obtain ⟨z', hz'⟩ := hgg' t i j e x
  rw [diagMap_sComp hg hg', ← hy, ← hz] at hz'
  obtain rfl := s''.eq_of_inclMap_eq hz'
  exact ⟨y, hy⟩

/-- A simplex between the targets that respects the pieces extends to a square with given maps of
the discarded members, when families of open embeddings factor. -/
theorem exists_isSquare_of_tgt (hfac : HasFactors) {g : (sHom s.tgtFam s'.tgtFam).obj d}
    {hg : HomSimplex.index g = some} (hr : Respects s s' g hg)
    (f : ∀ i, α i = none → (embeddingSpace (s.src i).space (s'.src i).space).obj d) :
    ∃ (h : (sHom s.srcFam s'.srcFam).obj d) (hh : HomSimplex.index h = some),
      IsSquare s s' (h, g) ∧ ∀ i (e : α i = none), diagMap h hh i = f i e := by
  have key : ∀ i, ∃ a : (embeddingSpace (s.src i).space (s'.src i).space).obj d,
      (∀ j (e : α i = some j) t x, (diagMap g hg j).1 (t, s.inclMap i j e x) =
        s'.inclMap i j e (a.1 (t, x))) ∧ ∀ e : α i = none, a = f i e := by
    intro i
    by_cases hn : α i = none
    · exact ⟨f i hn, fun j e => (Option.some_ne_none j (e.symm.trans hn)).elim, fun _ => rfl⟩
    · obtain ⟨j, hi⟩ := Option.ne_none_iff_exists'.1 hn
      choose a ha using fun z : (Fin d.unop.len → ℝ) × (s.src i).space.carrier =>
        hr z.1 i j hi z.2
      let b : (embeddingSpace (s.src i).space (s'.tgt j).space).obj d :=
        (embeddingSpace.comp _ _ _).app d
          ((embeddingSpace _ _).map (d.unop.const ⦋0⦌ 0).op (s.incl i j hi), diagMap g hg j)
      have hb : ∀ z, s'.inclMap i j hi (a z) = b.1 z := fun z => (ha z).trans
        (congrArg (fun u => (diagMap g hg j).1 (z.1, (s.incl i j hi).1 (u, z.2)))
          (Subsingleton.elim _ _))
      refine ⟨⟨a, hfac _ _ _ (s'.incl i j hi) d b a hb⟩, fun j' e t x => ?_,
        fun e => (hn e).elim⟩
      obtain rfl : j = j' := Option.some_injective _ (hi.symm.trans e)
      exact (ha (t, x)).symm
  choose a ha ha' using key
  exact ⟨diagSimplex a, rfl, isSquare_iff.2 ⟨rfl, hg, fun i j e t x => ha i j e t x⟩,
    fun i e => ha' i e⟩

end Splitting

end Topology.SnglrFam
