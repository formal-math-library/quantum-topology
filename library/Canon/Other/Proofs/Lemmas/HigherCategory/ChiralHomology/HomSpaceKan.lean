import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GluedKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Gluing
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsAndFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift

/-!
# The spaces of maps of discs and families are Kan complexes

Families of rectilinear embeddings and families of discs in members are known by their members,
and families on the sets of a finite closed cover of a simplex which agree on overlaps glue. So
horns of them are filled by pulling back along the retraction of the simplex onto the horn, and
the coherent nerve of the category of discs and families is a quasicategory.

## Main results

* `Canon.DiscsAndFamilies.kanComplex_homSpace`
* `Canon.DiscsAndFamilies.quasicategory_nerve`
-/

open CategoryTheory Opposite Set Simplicial

namespace Canon

variable {n l l' : ℕ} {ι : Type*} [Finite ι] {C : ι → Set (TopologicalSimplex l')}

namespace DiscMap

/-- Families of maps of discs given on the sets of a closed cover, with equal members on overlaps,
glue. -/
theorem exists_glue (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (r : ∀ j, C(C j, TopologicalSimplex l)) (σ : ι → DiscMap n l)
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (σ j).comap (ContinuousMap.const (TopologicalSimplex 0) (r j ⟨x, h⟩)) =
        (σ j').comap (ContinuousMap.const _ (r j' ⟨x, h'⟩))) :
    ∃ τ : DiscMap n l', ∀ j (x : C j),
      τ.comap (ContinuousMap.const (TopologicalSimplex 0) x.1) =
        (σ j).comap (ContinuousMap.const _ (r j x)) := by
  choose sel hsel using hcov
  let u : TopologicalSimplex l' → TopologicalSimplex l := fun x ↦ r (sel x) ⟨x, hsel x⟩
  let o : TopologicalSimplex 0 := stdSimplex.vertex 0
  let F : Disc n → TopologicalSimplex l' → Bordism.Ambient n :=
    fun y s ↦ (σ (sel s)).toFun y (u s)
  have hfun : ∀ j (x : C j) y, F y x.1 = (σ j).toFun y (r j x) := fun j x y ↦
    congrArg (fun d : DiscMap n 0 ↦ d.toFun y o) (hagree (sel x.1) j x.1 (hsel x.1) x.2)
  let H : C(TopologicalSimplex l' × (Disc n × unitInterval), Matrix (Fin n) (Fin n) ℝ) :=
    ⟨fun p ↦ (σ (sel p.1)).homotopy ((p.2.1, u p.1), p.2.2),
      continuous_glue hC (fun x ↦ ⟨sel x, hsel x⟩)
        (fun j ↦ (σ j).homotopy.comp ⟨fun p ↦ ((p.2.1, r j p.1), p.2.2), by fun_prop⟩)
        fun j x z ↦ congrArg (fun d : DiscMap n 0 ↦ d.homotopy ((z.1, o), z.2))
          (hagree (sel x.1) j x.1 (hsel x.1) x.2)⟩
  have hsmooth : ∀ N, Bordism.IsSmoothAlongFibres
      (discExtend fun x s ↦ Bordism.projLinear n N (F x s)) (Metric.ball 0 1 ×ˢ univ) := fun N ↦ by
    refine .of_closedCover Metric.isOpen_ball hC (fun t _ ↦ ⟨sel t, hsel t⟩)
      (g := fun j q ↦ discExtend (fun x s ↦ Bordism.projLinear n N ((σ j).toFun x s))
        (q.1, r j q.2)) (fun j ↦ ((σ j).smooth N).pullback (r j).continuous) fun j t _ e he ↦ ?_
    exact (discExtend_coe _ ⟨e, he⟩ _).trans
      ((congrArg (Bordism.projLinear n N) (hfun j t _)).trans (discExtend_coe
        (fun x s ↦ Bordism.projLinear n N ((σ j).toFun x s)) ⟨e, he⟩ (r j t)).symm)
  let τ : DiscMap n l' :=
    { toFun := F
      homotopy := H.comp ⟨fun q ↦ (q.1.2, (q.1.1, q.2)), by fun_prop⟩
      smooth := hsmooth
      injective := fun s ↦ (σ (sel s)).injective (u s)
      det_ne_zero := fun q ↦ (σ (sel q.1.2)).det_ne_zero _
      homotopy_zero := fun p ↦ (σ (sel p.2)).homotopy_zero _ }
  exact ⟨τ, fun j x ↦ (DiscMap.ext rfl (ContinuousMap.ext fun _ ↦ rfl) :
    τ.comap (ContinuousMap.const (TopologicalSimplex 0) x.1) =
      (σ (sel x.1)).comap (ContinuousMap.const _ (u x.1))).trans
    (hagree (sel x.1) j x.1 (hsel x.1) x.2)⟩

end DiscMap

namespace DiscsInMembers

variable {X Y : SegalGamma} {a : SimplexCategory} {T : Fin Y.card → FramedMember n a}

theorem disc_congr {d d' : DiscsInMembers T X l} (e : d = d') (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (h' : d'.map.toFun i ≠ none) : d.disc i h = d'.disc i h' := by
  subst e
  rfl

/-- Discs in members given on the sets of a closed cover, with equal members on overlaps, glue. -/
theorem exists_glue (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (r : ∀ j, C(C j, TopologicalSimplex l)) (σ : ι → DiscsInMembers T X l)
    (hmap : ∀ j j', (σ j).map = (σ j').map)
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (σ j).comap (ContinuousMap.const (TopologicalSimplex 0) (r j ⟨x, h⟩)) =
        (σ j').comap (ContinuousMap.const _ (r j' ⟨x, h'⟩))) :
    ∃ τ : DiscsInMembers T X l', ∀ j (x : C j),
      τ.comap (ContinuousMap.const (TopologicalSimplex 0) x.1) =
        (σ j).comap (ContinuousMap.const _ (r j x)) := by
  obtain ⟨j₀, -⟩ := hcov (stdSimplex.vertex 0)
  let o : TopologicalSimplex 0 := stdSimplex.vertex 0
  have hne : ∀ j {i : Fin X.card}, (σ j₀).map.toFun i ≠ none → (σ j).map.toFun i ≠ none :=
    fun j i h ↦ by rwa [hmap j j₀]
  choose D hD using fun (i : Fin X.card) (h : (σ j₀).map.toFun i ≠ none) ↦
    DiscMap.exists_glue hC hcov r (fun j ↦ (σ j).disc i (hne j h)) fun j j' x hx hx' ↦
      disc_congr (hagree j j' x hx hx') i (hne j h) (hne j' h)
  choose sel hsel using hcov
  let u : TopologicalSimplex l' → TopologicalSimplex l := fun x ↦ r (sel x) ⟨x, hsel x⟩
  let base : C(TopologicalSimplex l', TopologicalSimplex a.len) :=
    ⟨fun x ↦ (σ (sel x)).base (u x), (continuous_glue hC (fun x ↦ ⟨sel x, hsel x⟩)
      (Z := Unit) (F := fun p ↦ (σ (sel p.1)).base (u p.1))
      (fun j ↦ (σ j).base.comp ((r j).comp ContinuousMap.fst))
      fun j x _ ↦ congrArg (fun d : DiscsInMembers T X 0 ↦ d.base o)
        (hagree (sel x.1) j x.1 (hsel x.1) x.2)).comp (continuous_id.prodMk
            (continuous_const (y := ())))⟩
  have hfun : ∀ i h s y, (D i h).toFun y s = ((σ (sel s)).disc i (hne _ h)).toFun y (u s) :=
    fun i h s y ↦ congrArg (fun d : DiscMap n 0 ↦ d.toFun y o) (hD i h (sel s) ⟨s, hsel s⟩)
  let τ : DiscsInMembers T X l' :=
    { map := (σ j₀).map
      base := base
      disc := D
      inside := fun i h j hj ↦ by
        have hin : ∀ s, ((σ (sel s)).disc i (hne _ h)).LiesIn (T j) (σ (sel s)).base := fun s ↦
          (σ (sel s)).inside i _ j (by rw [hmap (sel s) j₀]; exact hj)
        refine ⟨fun x s ↦ ?_, fun N x s e ↦ ?_⟩
        · rw [hfun i h s x]
          exact (hin s).mem x (u s)
        · have hT : ∀ (p q : Bordism.Ambient n) (hp : (p, base s) ∈ (T j).carrier)
              (hq : (q, base s) ∈ (T j).carrier) (v : Fin n), p = q →
              (T j).framing.vec ⟨_, hp⟩ v = (T j).framing.vec ⟨_, hq⟩ v := by
            rintro p q hp hq v rfl
            rfl
          refine Eq.trans ?_ (((hin s).2 N x (u s) e).trans (Finset.sum_congr rfl fun v _ ↦ ?_))
          · refine congrArg (fun f ↦ fderiv ℝ f x.1 (EuclideanSpace.single e 1)) (funext fun y ↦ ?_)
            unfold discExtend
            split
            · exact congrArg (Bordism.projLinear n N) (hfun i h s _)
            · rfl
          · refine congrArg₂ (fun (c : Matrix (Fin n) (Fin n) ℝ) w ↦
              c v e • Bordism.projLinear n N w) ?_ (hT _ _ _ _ v (hfun i h s x).symm)
            exact (congrArg (fun d : DiscMap n 0 ↦ d.homotopy ((x, o), 1))
              (hD i h (sel s) ⟨s, hsel s⟩)).symm
      disjoint := fun i i' h h' hne' he x y s ↦ by
        rw [hfun i h s x, hfun i' h' s y]
        exact (σ (sel s)).disjoint i i' _ _ hne' (by rw [hmap (sel s) j₀]; exact he) x y (u s) }
  exact ⟨τ, fun j x ↦ DiscsInMembers.ext (hmap j₀ j)
    (ContinuousMap.ext fun _ ↦ congrArg (fun d : DiscsInMembers T X 0 ↦ d.base o)
      (hagree (sel x.1) j x.1 (hsel x.1) x.2))
    fun i h _ ↦ hD i h j x⟩

end DiscsInMembers

namespace DiscsAndFamiliesHom

variable {X Y : SegalGamma ⊕ FamilyTuple n}

/-- Simplices of maps with the same members are equal. -/
theorem eq_of_member {f g : DiscsAndFamiliesHom n X Y l}
    (h : ∀ s, f.comap (ContinuousMap.const (TopologicalSimplex 0) s) =
      g.comap (ContinuousMap.const _ s)) : f = g := by
  cases f with
  | discs f =>
    cases g with
    | discs g =>
      exact congrArg DiscsAndFamiliesHom.discs
        (RectilinearFamily.eq_of_member fun s ↦ DiscsAndFamiliesHom.discs.inj (h s))
  | embedding d =>
    cases g with
    | embedding d' =>
      have h' : ∀ s, d.comap (ContinuousMap.const (TopologicalSimplex 0) s) =
          d'.comap (ContinuousMap.const _ s) := fun s ↦ DiscsAndFamiliesHom.embedding.inj (h s)
      refine congrArg DiscsAndFamiliesHom.embedding (DiscsInMembers.ext
        (congrArg DiscsInMembers.map (h' (stdSimplex.vertex 0)) : _)
        (ContinuousMap.ext fun s ↦ congrArg
          (fun d : DiscsInMembers _ _ 0 ↦ d.base (stdSimplex.vertex 0)) (h' s))
        fun i h₁ h₂ ↦ ?_)
      have hd : ∀ s, (d.disc i h₁).comap (ContinuousMap.const (TopologicalSimplex 0) s) =
          (d'.disc i h₂).comap (ContinuousMap.const _ s) :=
        fun s ↦ DiscsInMembers.disc_congr (h' s) i h₁ h₂
      exact DiscMap.ext (funext fun x ↦ funext fun s ↦ congrArg
          (fun e : DiscMap n 0 ↦ e.toFun x (stdSimplex.vertex 0)) (hd s))
        (ContinuousMap.ext fun q ↦ congrArg
          (fun e : DiscMap n 0 ↦ e.homotopy ((q.1.1, stdSimplex.vertex 0), q.2)) (hd q.1.2))
  | families φ =>
    cases g with
    | families ψ =>
      exact congrArg DiscsAndFamiliesHom.families
        (DiscsAndFamiliesHom.families.inj (h (stdSimplex.vertex 0)))

theorem comap_comap {l'' : ℕ} (f : DiscsAndFamiliesHom n X Y l)
    (v : C(TopologicalSimplex l'', TopologicalSimplex l'))
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (f.comap u).comap v = f.comap (u.comp v) := by
  cases f <;> rfl

/-- Simplices of maps given on the sets of a closed cover, with equal members on overlaps and one
map of pointed sets, glue. -/
theorem exists_glue (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (r : ∀ j, C(C j, TopologicalSimplex l)) (σ : ι → DiscsAndFamiliesHom n X Y l)
    (hcommon : ∀ j j', ∃ a b, (σ j).comap (ContinuousMap.const (TopologicalSimplex 0) a) =
      (σ j').comap (ContinuousMap.const _ b))
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (σ j).comap (ContinuousMap.const (TopologicalSimplex 0) (r j ⟨x, h⟩)) =
        (σ j').comap (ContinuousMap.const _ (r j' ⟨x, h'⟩))) :
    ∃ τ : DiscsAndFamiliesHom n X Y l', ∀ j (x : C j),
      τ.comap (ContinuousMap.const (TopologicalSimplex 0) x.1) =
        (σ j).comap (ContinuousMap.const _ (r j x)) := by
  obtain ⟨j₀, -⟩ := hcov (stdSimplex.vertex 0)
  rcases X with X | T <;> rcases Y with Y | T'
  · choose f hf using fun j ↦ show ∃ f, σ j = .discs f by cases σ j; exact ⟨_, rfl⟩
    simp only [hf] at hcommon hagree ⊢
    obtain ⟨τ, -, hτ⟩ := RectilinearFamily.exists_glue hC hcov r f (f j₀).map (fun j ↦ by
      obtain ⟨a, b, e⟩ := hcommon j j₀
      have h := (DiscsAndFamiliesHom.discs.inj (show
        DiscsAndFamiliesHom.discs ((f j).comap (ContinuousMap.const _ a)) =
          .discs ((f j₀).comap (ContinuousMap.const _ b)) from e))
      exact congrArg (fun g : RectilinearFamily n _ _ 0 ↦ g.map) h : _)
      fun j j' x h h' ↦ DiscsAndFamiliesHom.discs.inj (hagree j j' x h h')
    exact ⟨.discs τ, fun j x ↦ congrArg DiscsAndFamiliesHom.discs (hτ j x)⟩
  · choose f hf using fun j ↦ show ∃ f, σ j = .embedding f by cases σ j; exact ⟨_, rfl⟩
    simp only [hf] at hcommon hagree ⊢
    obtain ⟨τ, hτ⟩ := DiscsInMembers.exists_glue hC hcov r f (fun j j' ↦ by
      obtain ⟨a, b, e⟩ := hcommon j j'
      have h := (DiscsAndFamiliesHom.embedding.inj (show
        DiscsAndFamiliesHom.embedding ((f j).comap (ContinuousMap.const _ a)) =
          .embedding ((f j').comap (ContinuousMap.const _ b)) from e))
      exact congrArg (fun g : DiscsInMembers _ _ 0 ↦ g.map) h : _)
      fun j j' x h h' ↦ DiscsAndFamiliesHom.embedding.inj (hagree j j' x h h')
    exact ⟨.embedding τ, fun j x ↦ congrArg DiscsAndFamiliesHom.embedding (hτ j x)⟩
  · exact nomatch σ j₀
  · choose f hf using fun j ↦ show ∃ f, σ j = .families f by cases σ j; exact ⟨_, rfl⟩
    simp only [hf] at hcommon hagree ⊢
    refine ⟨.families (f j₀), fun j x ↦ ?_⟩
    obtain ⟨a, b, e⟩ := hcommon j₀ j
    exact congrArg DiscsAndFamiliesHom.families (DiscsAndFamiliesHom.families.inj e)

end DiscsAndFamiliesHom

namespace DiscsAndFamilies

/-- The spaces of maps of discs and families are Kan complexes. -/
instance kanComplex_homSpace (X Y : SegalGamma ⊕ FamilyTuple n) :
    SSet.KanComplex (homSpace n X Y) :=
  kanComplex_of_glue
    (fun f s ↦ DiscsAndFamiliesHom.comap (ContinuousMap.const (TopologicalSimplex 0) s) f)
    (fun g f _ ↦ DiscsAndFamiliesHom.comap_comap f _ (TopologicalSimplex.map g))
    DiscsAndFamiliesHom.eq_of_member
    fun hC hcov r σ hcommon hagree ↦
      DiscsAndFamiliesHom.exists_glue hC hcov r σ hcommon hagree

/-- The coherent nerve of discs and families is a quasicategory. -/
instance quasicategory_nerve : SSet.Quasicategory (nerve n) := by
  have : ∀ X Y : ForgetEnrichment SSet.{0} (DiscsAndFamilies n),
      SSet.KanComplex (X ⟶[SSet.{0}] Y) := fun X Y ↦ kanComplex_homSpace _ _
  exact CategoryTheory.SimplicialNerve.quasicategory

end DiscsAndFamilies

end Canon
