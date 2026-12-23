import Canon.Other.Proofs.HigherCategory.FactorizationHomology.LittleDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve

/-!
# Little discs have Kan complexes of maps

Families of rectilinear embeddings with one map of pointed sets glue over finite closed covers of a
simplex, so horns of them are filled along the retraction of a simplex onto a horn. Hence the
mapping spaces of little discs, and their parts with a condition on the map of pointed sets, are
Kan complexes, and the nerve of little discs is a quasicategory.

## Main results

* `Canon.LittleDiscs.kanComplex_homSpace`
* `Canon.LittleDiscs.kanComplex_mapPart`
-/

open CategoryTheory Opposite Set Simplicial

namespace Canon

variable {n : ℕ} {X Y : SegalGamma} {l l' : ℕ}

namespace RectilinearFamily

/-- The member of a family over a point of the simplex. -/
def member (f : RectilinearFamily n X Y l) (s : TopologicalSimplex l) :
    RectilinearFamily n X Y 0 :=
  f.comap (ContinuousMap.const (TopologicalSimplex 0) s)

/-- Families with the same members are equal. -/
theorem eq_of_member {f g : RectilinearFamily n X Y l} (h : ∀ s, f.member s = g.member s) :
    f = g :=
  RectilinearFamily.ext
    (congrArg (fun φ : RectilinearFamily n X Y 0 ↦ φ.map) (h (stdSimplex.vertex 0)) :)
    (funext fun i ↦ ContinuousMap.ext fun s ↦ congrArg
      (fun φ : RectilinearFamily n X Y 0 ↦ φ.centre i (stdSimplex.vertex 0)) (h s))
    (funext fun i ↦ ContinuousMap.ext fun s ↦ congrArg
      (fun φ : RectilinearFamily n X Y 0 ↦ φ.radius i (stdSimplex.vertex 0)) (h s))

variable {ι : Type*} [Finite ι] {C : ι → Set (TopologicalSimplex l')}

/-- Families with one map of pointed sets, given on the members of a finite closed cover of a
simplex and with the same members on overlaps, glue. -/
theorem exists_glue (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (r : ∀ j, C(C j, TopologicalSimplex l)) (σ : ι → RectilinearFamily n X Y l) (φ : X ⟶ Y)
    (hmap : ∀ j, (σ j).map = φ)
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (σ j).member (r j ⟨x, h⟩) = (σ j').member (r j' ⟨x, h'⟩)) :
    ∃ τ : RectilinearFamily n X Y l',
      τ.map = φ ∧ ∀ j (x : C j), τ.member x = (σ j).member (r j x) := by
  choose sel hsel using hcov
  let u : TopologicalSimplex l' → TopologicalSimplex l := fun x ↦ r (sel x) ⟨x, hsel x⟩
  let o : TopologicalSimplex 0 := stdSimplex.vertex 0
  let c : Fin X.card → C(TopologicalSimplex l', EuclideanSpace ℝ (Fin n)) := fun i ↦
    ⟨fun x ↦ (σ (sel x)).centre i (u x),
      (continuous_glue (Z := Unit) (F := fun p ↦ (σ (sel p.1)).centre i (u p.1)) hC
        (fun x ↦ ⟨sel x, hsel x⟩) (fun j ↦ ⟨fun p ↦ (σ j).centre i (r j p.1), by fun_prop⟩)
        fun j x _ ↦ congrArg (fun ψ : RectilinearFamily n X Y 0 ↦ ψ.centre i o)
          (hagree (sel x.1) j x.1 (hsel x.1) x.2)).comp
            (continuous_id.prodMk (continuous_const (y := ())))⟩
  let ρ : Fin X.card → C(TopologicalSimplex l', ℝ) := fun i ↦
    ⟨fun x ↦ (σ (sel x)).radius i (u x),
      (continuous_glue (Z := Unit) (F := fun p ↦ (σ (sel p.1)).radius i (u p.1)) hC
        (fun x ↦ ⟨sel x, hsel x⟩) (fun j ↦ ⟨fun p ↦ (σ j).radius i (r j p.1), by fun_prop⟩)
        fun j x _ ↦ congrArg (fun ψ : RectilinearFamily n X Y 0 ↦ ψ.radius i o)
          (hagree (sel x.1) j x.1 (hsel x.1) x.2)).comp
            (continuous_id.prodMk (continuous_const (y := ())))⟩
  let τ : RectilinearFamily n X Y l' :=
    { map := φ
      centre := c
      radius := ρ
      radius_pos := fun i s ↦ (σ (sel s)).radius_pos i (u s)
      inside := fun i s h ↦ (σ (sel s)).inside i (u s) (by rwa [hmap])
      separated := fun i i' s hne h h' ↦
        (σ (sel s)).separated i i' (u s) hne (by rwa [hmap]) (by rwa [hmap])
      centre_of_none := fun i h ↦ ContinuousMap.ext fun s ↦ by
        show (σ (sel s)).centre i (u s) = _
        rw [(σ (sel s)).centre_of_none i (by rwa [hmap])]
        rfl
      radius_of_none := fun i h ↦ ContinuousMap.ext fun s ↦ by
        show (σ (sel s)).radius i (u s) = _
        rw [(σ (sel s)).radius_of_none i (by rwa [hmap])]
        rfl
      radius_of_dim_zero := fun h i ↦ ContinuousMap.ext fun s ↦ by
        show (σ (sel s)).radius i (u s) = _
        rw [(σ (sel s)).radius_of_dim_zero h i]
        rfl }
  exact ⟨τ, rfl, fun j x ↦
    (RectilinearFamily.ext (hmap (sel x.1)).symm rfl rfl :
      τ.member x.1 = (σ (sel x.1)).member (u x.1)).trans (hagree (sel x.1) j x.1 (hsel x.1) x.2)⟩

end RectilinearFamily

namespace LittleDiscs

open RectilinearFamily

variable (n X Y)

/-- A horn of families has a filler whose map of pointed sets is that of a face and whose members
are members of the faces. -/
theorem exists_hornFiller_map {l : ℕ} {i : Fin (l + 2)}
    {f : ∀ j : Fin (l + 2), j ≠ i → ((Δ[l] : SSet.{0}) ⟶ homSpace n X Y)}
    (hf : SSet.horn.IsCompatible f) :
    ∃ (τ : RectilinearFamily n X Y (l + 1)) (j : {j // j ≠ i}),
      (∀ j hj, SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm τ = f j hj) ∧
        τ.map = RectilinearFamily.map (SSet.yonedaEquiv (f j.1 j.2)) ∧
        ∀ s, ∃ (k : {j // j ≠ i}) (x : TopologicalSimplex l),
          τ.member s = RectilinearFamily.member (SSet.yonedaEquiv (f k.1 k.2)) x := by
  let σ : {j // j ≠ i} → RectilinearFamily n X Y l := fun j ↦ SSet.yonedaEquiv (f j.1 j.2)
  have hσ : ∀ j k a b, TopologicalSimplex.map (SimplexCategory.δ j.1) a =
      TopologicalSimplex.map (SimplexCategory.δ k.1) b → (σ j).member a = (σ k).member b :=
    horn_face_agree hf
      (fun (x : RectilinearFamily n X Y l) a (y : RectilinearFamily n X Y l) b ↦
        x.member a = y.member b)
      (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ Eq.symm) fun q _ _ _ _ _ he c ↦
        congrArg (fun φ : RectilinearFamily n X Y q ↦ φ.member c) he
  have hmap : ∀ j k, (σ j).map = (σ k).map := fun j k ↦ by
    wlog hjk : j.1 ≤ k.1 generalizing j k
    · exact (this k j (le_of_not_ge hjk)).symm
    rcases hjk.eq_or_lt with e | hlt
    · rw [show j = k from Subtype.ext e]
    · cases l with
      | zero =>
        have := j.2
        have := k.2
        omega
      | succ q =>
        have hc := congrArg SSet.yonedaEquiv (hf.δ_pred_comp j.1 k.1 j.2 k.2 hlt)
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc
        exact congrArg (fun φ : RectilinearFamily n X Y q ↦ φ.map) hc
  obtain ⟨C, r, hC, hcov, hface, hov⟩ := TopologicalSimplex.exists_hornRetraction i
  obtain ⟨j₀, -⟩ := hcov (stdSimplex.vertex 0)
  obtain ⟨τ, hφ, hτ⟩ := exists_glue hC hcov r σ (σ j₀).map (fun j ↦ hmap j j₀)
    fun j k x h h' ↦ hσ j k _ _ (hov j k x h h')
  refine ⟨τ, j₀, fun j hj ↦ SSet.yonedaEquiv.injective ?_, hφ, fun s ↦ ?_⟩
  swap
  · obtain ⟨k, hk⟩ := hcov s
    exact ⟨k, _, hτ k ⟨s, hk⟩⟩
  refine (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_
  refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
  refine eq_of_member (g := σ ⟨j, hj⟩) fun u ↦ ?_
  obtain ⟨hu, hr⟩ := hface ⟨j, hj⟩ u
  exact (hτ ⟨j, hj⟩ ⟨_, hu⟩).trans (congrArg (σ ⟨j, hj⟩).member hr)

/-- The mapping spaces of little discs are Kan complexes. -/
instance kanComplex_homSpace : SSet.KanComplex (homSpace n X Y) :=
  SSet.KanComplex.iff.2 fun _ _ _ hf ↦
    let ⟨_, _, hτ, _, _⟩ := exists_hornFiller_map n X Y hf
    ⟨_, hτ⟩

/-- The families whose map of pointed sets satisfies a condition. -/
def mapPart (P : (X ⟶ Y) → Prop) : (homSpace n X Y).Subcomplex where
  obj _ := {f | P (RectilinearFamily.map f)}
  map _ _ hf := hf

/-- The families whose map of pointed sets satisfies a condition form a Kan complex. -/
instance kanComplex_mapPart (P : (X ⟶ Y) → Prop) :
    SSet.KanComplex (mapPart n X Y P : SSet.{0}) := by
  refine SSet.KanComplex.iff.2 fun l i f hf ↦ ?_
  have hf' : SSet.horn.IsCompatible fun j hj ↦ f j hj ≫ (mapPart n X Y P).ι := by
    cases l with
    | zero => trivial
    | succ l =>
      intro j k hj hk hjk
      simp only [← Category.assoc, hf j k hj hk hjk]
  obtain ⟨τ, j₀, hτ, hm, -⟩ := exists_hornFiller_map n X Y hf'
  have hP : τ ∈ (mapPart n X Y P).obj (op ⦋l + 1⦌) := by
    show P τ.map
    rw [hm]
    exact (SSet.yonedaEquiv (f j₀.1 j₀.2)).2
  refine ⟨SSet.yonedaEquiv.symm ⟨τ, hP⟩, fun j hj ↦ (cancel_mono (mapPart n X Y P).ι).1 ?_⟩
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (hτ j hj))
  exact congrArg (SSet.stdSimplex.δ j ≫ ·) (SSet.yonedaEquiv.injective rfl)

instance quasicategory_nerve : SSet.Quasicategory (nerve n) := by
  have : ∀ X Y : ForgetEnrichment SSet.{0} (LittleDiscs n),
      SSet.KanComplex (X ⟶[SSet.{0}] Y) := fun X Y ↦
    kanComplex_homSpace n (ForgetEnrichment.to _ X).index (ForgetEnrichment.to _ Y).index
  exact SimplicialNerve.quasicategory

end LittleDiscs

end Canon
