import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Gluing
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscImages

/-!
# Spaces of framed embeddings of discs are Kan complexes

A family of framed embeddings over a simplex is known by its members, so families on the members of
a finite closed cover of a simplex which agree on overlaps glue, and a horn of families is filled by
pulling back along the retraction of the simplex onto the horn. The same holds of any condition on
members, such as landing in a subset.

## Main results

* `Canon.FramedEmbeddingFamily.kanComplex_space`, `Canon.FramedEmbeddingFamily.kanComplex_landing`,
  `Canon.FramedEmbeddingFamily.kanComplex_centresIn`
-/

open CategoryTheory Opposite Set Simplicial

namespace Canon.FramedEmbeddingFamily

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {k l l' : ℕ}

/-- The member of a family over a point of the simplex. -/
noncomputable def member (f : FramedEmbeddingFamily M k l) (s : TopologicalSimplex l) :
    FramedEmbeddingFamily M k 0 :=
  f.comap (ContinuousMap.const (TopologicalSimplex 0) s)

theorem member_comap (f : FramedEmbeddingFamily M k l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) (s : TopologicalSimplex l') :
    (f.comap u).member s = f.member (u s) :=
  rfl

/-- Families with the same members are equal. -/
theorem eq_of_member {f g : FramedEmbeddingFamily M k l} (h : ∀ s, f.member s = g.member s) :
    f = g :=
  FramedEmbeddingFamily.ext
    (funext fun i ↦ funext fun x ↦ funext fun s ↦ congrArg
      (fun φ : FramedEmbeddingFamily M k 0 ↦ φ.toFun i x (stdSimplex.vertex 0)) (h s))
    (ContinuousMap.ext fun q ↦ congrArg
      (fun φ : FramedEmbeddingFamily M k 0 ↦ φ.homotopy ((q.1.1, stdSimplex.vertex 0), q.2))
      (h q.1.2))

variable {ι : Type*} [Finite ι] {C : ι → Set (TopologicalSimplex l')}

/-- Families given on the members of a finite closed cover of a simplex, with the same members on
overlaps, glue. -/
theorem exists_glue (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (r : ∀ j, C(C j, TopologicalSimplex l)) (σ : ι → FramedEmbeddingFamily M k l)
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (σ j).member (r j ⟨x, h⟩) = (σ j').member (r j' ⟨x, h'⟩)) :
    ∃ τ : FramedEmbeddingFamily M k l',
      ∀ j (x : C j), τ.member x = (σ j).member (r j x) := by
  choose sel hsel using hcov
  let u : TopologicalSimplex l' → TopologicalSimplex l := fun x ↦ r (sel x) ⟨x, hsel x⟩
  let o : TopologicalSimplex 0 := stdSimplex.vertex 0
  have hfun : ∀ j (x : C j) i y,
      (σ (sel x.1)).toFun i y (u x.1) = (σ j).toFun i y (r j x) := fun j x i y ↦
    congrArg (fun φ : FramedEmbeddingFamily M k 0 ↦ φ.toFun i y o)
      (hagree (sel x.1) j x.1 (hsel x.1) x.2)
  let F : Fin k → Disc n → TopologicalSimplex l' → M.carrier :=
    fun i y s ↦ (σ (sel s)).toFun i y (u s)
  let H : C(TopologicalSimplex l' × ((Fin k × Disc n) × unitInterval), Matrix (Fin n) (Fin n) ℝ) :=
    ⟨fun p ↦ (σ (sel p.1)).homotopy ((p.2.1, u p.1), p.2.2),
      continuous_glue hC (fun x ↦ ⟨sel x, hsel x⟩)
        (fun j ↦ (σ j).homotopy.comp ⟨fun p ↦ ((p.2.1, r j p.1), p.2.2), by fun_prop⟩)
        fun j x z ↦ congrArg
          (fun φ : FramedEmbeddingFamily M k 0 ↦ φ.homotopy ((z.1, o), z.2))
          (hagree (sel x.1) j x.1 (hsel x.1) x.2)⟩
  have hsmooth : ∀ i, Bordism.IsSmoothAlongFibres (discExtend fun x s ↦ (F i x s : E))
      (Metric.ball 0 1 ×ˢ univ) := fun i ↦ by
    refine .of_closedCover Metric.isOpen_ball hC (fun t _ ↦ ⟨sel t, hsel t⟩)
      (g := fun j q ↦ discExtend (fun x s ↦ ((σ j).toFun i x s : E)) (q.1, r j q.2))
      (fun j ↦ ((σ j).smooth i).pullback (r j).continuous) fun j t _ e he ↦ ?_
    exact (discExtend_coe _ ⟨e, he⟩ _).trans
      ((congrArg Subtype.val (hfun j t i _)).trans
        (discExtend_coe (fun x s ↦ ((σ j).toFun i x s : E)) ⟨e, he⟩ (r j t)).symm)
  let τ : FramedEmbeddingFamily M k l' :=
    { toFun := F
      homotopy := H.comp ⟨fun q ↦ (q.1.2, (q.1.1, q.2)), by fun_prop⟩
      smooth := hsmooth
      injective := fun s ↦ (σ (sel s)).injective (u s)
      det_ne_zero := fun q ↦ (σ (sel q.1.2)).det_ne_zero _
      homotopy_zero := fun p ↦ (σ (sel p.2)).homotopy_zero _
      homotopy_one := fun i x s a ↦ (σ (sel s)).homotopy_one i x (u s) a }
  exact ⟨τ, fun j x ↦ (FramedEmbeddingFamily.ext rfl (ContinuousMap.ext fun _ ↦ rfl) :
    τ.member x.1 = (σ (sel x.1)).member (u x.1)).trans (hagree (sel x.1) j x.1 (hsel x.1) x.2)⟩

variable (M k)

/-- A horn of families has a filler each of whose members is a member of a face. -/
theorem exists_hornFiller_member {l : ℕ} {i : Fin (l + 2)}
    {f : ∀ j : Fin (l + 2), j ≠ i → ((Δ[l] : SSet.{0}) ⟶ space M k)}
    (hf : SSet.horn.IsCompatible f) :
    ∃ τ : FramedEmbeddingFamily M k (l + 1),
      (∀ j hj, SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm τ = f j hj) ∧
        ∀ s, ∃ (j : {j // j ≠ i}) (u : _),
          τ.member s = FramedEmbeddingFamily.member (SSet.yonedaEquiv (f j.1 j.2)) u := by
  let σ : {j // j ≠ i} → FramedEmbeddingFamily M k l := fun j ↦ SSet.yonedaEquiv (f j.1 j.2)
  have hσ : ∀ j k' a b, TopologicalSimplex.map (SimplexCategory.δ j.1) a =
      TopologicalSimplex.map (SimplexCategory.δ k'.1) b → (σ j).member a = (σ k').member b :=
    horn_face_agree hf
      (fun (x : FramedEmbeddingFamily M k l) a (y : FramedEmbeddingFamily M k l) b ↦
        x.member a = y.member b)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ Eq.symm) fun q _ _ _ _ _ he c ↦
        congrArg (fun φ : FramedEmbeddingFamily M k q ↦ φ.member c) he
  obtain ⟨C, r, hC, hcov, hface, hov⟩ := TopologicalSimplex.exists_hornRetraction i
  obtain ⟨τ, hτ⟩ := exists_glue hC hcov r σ fun j k' x h h' ↦ hσ j k' _ _ (hov j k' x h h')
  refine ⟨τ, fun j hj ↦ SSet.yonedaEquiv.injective ?_, fun s ↦ ?_⟩
  · refine (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_
    refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
    refine eq_of_member (g := σ ⟨j, hj⟩) fun u ↦ ?_
    obtain ⟨hu, hr⟩ := hface ⟨j, hj⟩ u
    refine (member_comap τ _ u).trans ?_
    exact (hτ ⟨j, hj⟩ ⟨_, hu⟩).trans (congrArg (σ ⟨j, hj⟩).member hr)
  · obtain ⟨j, hj⟩ := hcov s
    exact ⟨j, r j ⟨s, hj⟩, hτ j ⟨s, hj⟩⟩

/-- Spaces of framed embeddings of discs are Kan complexes. -/
instance kanComplex_space : SSet.KanComplex (space M k) :=
  SSet.KanComplex.iff.2 fun _ _ _ hf ↦
    let ⟨_, hτ, _⟩ := exists_hornFiller_member M k hf
    ⟨_, hτ⟩

/-- A subcomplex cut out by a condition on members is a Kan complex. -/
theorem kanComplex_of_forall_member (S : (space M k).Subcomplex)
    (P : FramedEmbeddingFamily M k 0 → Prop)
    (hS : ∀ (L : SimplexCategoryᵒᵖ) (f : FramedEmbeddingFamily M k L.unop.len),
      f ∈ S.obj L ↔ ∀ s, P (f.member s)) :
    SSet.KanComplex (S : SSet.{0}) := by
  refine SSet.KanComplex.iff.2 fun l i f hf ↦ ?_
  have hf' : SSet.horn.IsCompatible fun j hj ↦ f j hj ≫ S.ι := by
    cases l with
    | zero => trivial
    | succ l =>
      intro j k' hj hk hjk
      simp only [← Category.assoc, hf j k' hj hk hjk]
  obtain ⟨τ, hτ, hm⟩ := exists_hornFiller_member M k hf'
  have hτS : τ ∈ S.obj (op ⦋l + 1⦌) := (hS (op ⦋l + 1⦌) τ).2 fun s ↦ by
    obtain ⟨j, u, hju⟩ := hm s
    rw [hju]
    exact (hS (op ⦋l⦌) _).1 (SSet.yonedaEquiv (f j.1 j.2)).2 u
  refine ⟨SSet.yonedaEquiv.symm ⟨τ, hτS⟩, fun j hj ↦ (cancel_mono S.ι).1 ?_⟩
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (hτ j hj))
  exact congrArg (SSet.stdSimplex.δ j ≫ ·) (SSet.yonedaEquiv.injective rfl)

/-- The families landing in a subset form a Kan complex. -/
instance kanComplex_landing (V : Set M.carrier) : SSet.KanComplex (landing M k V : SSet.{0}) :=
  kanComplex_of_forall_member M k _ (fun φ ↦ ∀ i x, φ.toFun i x (stdSimplex.vertex 0) ∈ V)
    fun _ _ ↦ ⟨fun h s i x ↦ h i x s, fun h i x s ↦ h s i x⟩

/-- The families with centres in a subset form a Kan complex. -/
instance kanComplex_centresIn (V : Set M.carrier) :
    SSet.KanComplex (centresIn M k V : SSet.{0}) :=
  kanComplex_of_forall_member M k _ (fun φ ↦ ∀ i, φ.toFun i (centre n) (stdSimplex.vertex 0) ∈ V)
    fun _ _ ↦ ⟨fun h s i ↦ h i s, fun h i s ↦ h s i⟩

end Canon.FramedEmbeddingFamily
