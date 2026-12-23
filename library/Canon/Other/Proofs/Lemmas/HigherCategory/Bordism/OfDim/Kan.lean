import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Gluing
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The spaces of bordisms of any dimension are Kan complexes

Families of bordisms glue along finite closed covers of the simplex. A horn of families is filled
by the pullback along the retraction of the simplex onto the horn.

## Main results

* `Canon.Bordism.BordismFamilyOfDim.exists_glue`: gluing of families of bordisms.
* `Canon.kanComplex_pBordOfDim`: the values of `PBordOfDim D n` are Kan complexes.
-/

open CategoryTheory Opposite Simplicial Set

namespace Canon.Bordism

variable {D n m l l' : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory}

namespace BordismFamilyOfDim

/-- Pulling a family back along a map of simplices takes the preimage of each part. -/
theorem mem_reindex_part_iff (σ : BordismFamilyOfDim D n m k b.len) (f : a ⟶ b) {β : Fin m}
    {p : Point n a.len} :
    p ∈ (σ.reindex some (fun _ ↦ OrderHom.id) f).part β ↔
      (p.1, TopologicalSimplex.map f p.2) ∈ σ.part β := by
  refine ⟨fun ⟨_, _, hγ, hp⟩ ↦ Option.some_injective _ hγ ▸ hp, fun h ↦ ⟨?_, β, rfl, h⟩⟩
  exact (σ.isBordismFamily β).mem_box _ h

/-- Two families have the same member over a pair of parameters. -/
def SameMember (σ : BordismFamilyOfDim D n m k l) (s : TopologicalSimplex l)
    (σ' : BordismFamilyOfDim D n m k l') (s' : TopologicalSimplex l') : Prop :=
  (∀ i t, (σ.intervals i).lo t s = (σ'.intervals i).lo t s' ∧
      (σ.intervals i).hi t s = (σ'.intervals i).hi t s') ∧
    ∀ e β, (e, s) ∈ σ.part β ↔ (e, s') ∈ σ'.part β

/-- Having the same member is symmetric. -/
theorem SameMember.symm {σ : BordismFamilyOfDim D n m k l} {s : TopologicalSimplex l}
    {σ' : BordismFamilyOfDim D n m k l'} {s' : TopologicalSimplex l'} (h : σ.SameMember s σ' s') :
    σ'.SameMember s' σ s :=
  ⟨fun i t ↦ ⟨(h.1 i t).1.symm, (h.1 i t).2.symm⟩, fun e β ↦ (h.2 e β).symm⟩

/-- Having the same member is transitive. -/
theorem SameMember.trans {l'' : ℕ} {σ : BordismFamilyOfDim D n m k l} {s : TopologicalSimplex l}
    {σ' : BordismFamilyOfDim D n m k l'} {s' : TopologicalSimplex l'}
    {σ'' : BordismFamilyOfDim D n m k l''}
    {s'' : TopologicalSimplex l''} (h : σ.SameMember s σ' s') (h' : σ'.SameMember s' σ'' s'') :
    σ.SameMember s σ'' s'' :=
  ⟨fun i t ↦ ⟨(h.1 i t).1.trans (h'.1 i t).1, (h.1 i t).2.trans (h'.1 i t).2⟩,
    fun e β ↦ (h.2 e β).trans (h'.2 e β)⟩

/-- A reindexed family has the same member as the family at the image parameter. -/
theorem sameMember_reindex (σ : BordismFamilyOfDim D n m k b.len) (f : a ⟶ b)
    (s : TopologicalSimplex a.len) :
    (σ.reindex some (fun _ ↦ OrderHom.id) f).SameMember s σ (TopologicalSimplex.map f s) :=
  ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ σ.mem_reindex_part_iff f⟩

/-- Families with the same members are equal. -/
theorem eq_of_sameMember {σ σ' : BordismFamilyOfDim D n m k l} (h : ∀ s, σ.SameMember s σ' s) :
    σ = σ' :=
  BordismFamilyOfDim.ext
    (funext fun i ↦ IntervalFamily.ext (funext fun t ↦ funext fun s ↦ ((h s).1 i t).1)
      (funext fun t ↦ funext fun s ↦ ((h s).1 i t).2))
    (funext fun β ↦ Set.ext fun p ↦ (h p.2).2 p.1 β)

/-- Families with the same member have the same points over the two parameters. -/
theorem SameMember.mem_total_iff {σ : BordismFamilyOfDim D n m k l} {s : TopologicalSimplex l}
    {σ' : BordismFamilyOfDim D n m k l'} {s' : TopologicalSimplex l'} (h : σ.SameMember s σ' s')
    (e : Ambient n) : (e, s) ∈ σ.total ↔ (e, s') ∈ σ'.total := by
  simp only [BordismFamilyOfDim.total, mem_iUnion, h.2 e]

/-- Families with the same member have the same vertical tangents over the two parameters. -/
theorem SameMember.verticalTangent_total {σ : BordismFamilyOfDim D n m k l}
    {s : TopologicalSimplex l}
    {σ' : BordismFamilyOfDim D n m k l'} {s' : TopologicalSimplex l'} (h : σ.SameMember s σ' s')
    (e : Ambient n) : verticalTangent σ.total (e, s) = verticalTangent σ'.total (e, s') := by
  unfold verticalTangent fibre
  simp only [h.mem_total_iff]

variable {ι : Type*} [Finite ι] {C : ι → Set (TopologicalSimplex l')}

/-- Families of bordisms given on the members of a finite closed cover of a simplex, with the same
members on overlaps, glue. -/
theorem exists_glue (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (r : ∀ j, C(C j, TopologicalSimplex l)) (σ : ι → BordismFamilyOfDim D n m k l)
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (σ j).SameMember (r j ⟨x, h⟩) (σ j') (r j' ⟨x, h'⟩)) :
    ∃ τ : BordismFamilyOfDim D n m k l', ∀ j (x : C j), τ.SameMember x (σ j) (r j x) := by
  choose sel hsel using hcov
  have hlf : LocallyFinite C := locallyFinite_of_finite C
  have hU : ⋃ j, C j = univ := iUnion_eq_univ_iff.2 fun x ↦ ⟨sel x, hsel x⟩
  have hglue : ∀ f : ι → TopologicalSimplex l → ℝ, (∀ j, Continuous (f j)) →
      (∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'), f j (r j ⟨x, h⟩) = f j' (r j' ⟨x, h'⟩)) →
      Continuous fun x ↦ f (sel x) (r (sel x) ⟨x, hsel x⟩) := fun f hf hag ↦
    hlf.continuous hU hC fun j ↦ continuousOn_iff_continuous_domRestrict.2 <|
      ((hf j).comp (r j).continuous).congr fun x ↦ (hag (sel x.1) j x.1 (hsel x.1) x.2).symm
  let I : IntervalGrid k l' := fun i ↦
    { lo := fun t x ↦ ((σ (sel x)).intervals i).lo t (r (sel x) ⟨x, hsel x⟩)
      hi := fun t x ↦ ((σ (sel x)).intervals i).hi t (r (sel x) ⟨x, hsel x⟩)
      continuous_lo := fun t ↦ hglue (fun j ↦ ((σ j).intervals i).lo t)
        (fun j ↦ ((σ j).intervals i).continuous_lo t)
        fun j j' x h h' ↦ ((hagree j j' x h h').1 i t).1
      continuous_hi := fun t ↦ hglue (fun j ↦ ((σ j).intervals i).hi t)
        (fun j ↦ ((σ j).intervals i).continuous_hi t)
        fun j j' x h h' ↦ ((hagree j j' x h h').1 i t).2
      lo_lt_hi := fun t x ↦ ((σ (sel x)).intervals i).lo_lt_hi t _
      monotone_lo := fun x ↦ ((σ (sel x)).intervals i).monotone_lo _
      monotone_hi := fun x ↦ ((σ (sel x)).intervals i).monotone_hi _ }
  let M : Fin m → Set (Point n l') := fun β ↦
    {p | (p.1, r (sel p.2) ⟨p.2, hsel p.2⟩) ∈ (σ (sel p.2)).part β}
  have hM : ∀ β j (x : C j) e, (e, x.1) ∈ M β ↔ (e, r j x) ∈ (σ j).part β := fun β j x e ↦
    (hagree (sel x.1) j x.1 (hsel x.1) x.2).2 e β
  have hbox : ∀ β p, p ∈ M β → timeParam p ∈ I.box := fun β p hp ↦
    ((σ (sel p.2)).isBordismFamily β).mem_box _ hp
  have hbdd : ∀ β, Bornology.IsBounded ((fun p : Point n l' ↦ p.1.1) '' M β) := fun β ↦ by
    refine ((Bornology.isBounded_iUnion).2 fun j ↦ ((σ j).isBordismFamily β).bounded).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨_, (p.1, r (sel p.2) ⟨p.2, hsel p.2⟩), hp, rfl⟩
  have hclosed : ∀ β, ∀ p ∈ closure (M β), timeParam p ∈ I.box → p ∈ M β := by
    intro β p hp hpb
    let emb : ∀ j, Ambient n × C j → Point n l' := fun j y ↦ (y.1, y.2.1)
    have hMeq : M β = ⋃ j, emb j '' {y | (y.1, r j y.2) ∈ (σ j).part β} := by
      refine Set.ext fun q ↦ ⟨fun hq ↦ mem_iUnion.2
        ⟨sel q.2, (q.1, ⟨q.2, hsel q.2⟩), hq, rfl⟩, fun hq ↦ ?_⟩
      obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hq
      exact (hM β j y.2 y.1).2 hy
    rw [hMeq, closure_iUnion_of_finite] at hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    have hce : Topology.IsClosedEmbedding (emb j) :=
      Topology.IsClosedEmbedding.id.prodMap (hC j).isClosedEmbedding_subtypeVal
    rw [hce.closure_image_eq] at hj
    obtain ⟨y, hy, rfl⟩ := hj
    have hc : Continuous fun y : Ambient n × C j ↦ ((y.1, r j y.2) : Point n l) :=
      continuous_fst.prodMk ((r j).continuous.comp continuous_snd)
    refine (hM β j y.2 y.1).2 (((σ j).isBordismFamily β).isClosed _
      (map_mem_closure (f := fun y : Ambient n × C j ↦ ((y.1, r j y.2) : Point n l)) hc hy
        fun z hz ↦ hz) fun i ↦ ?_)
    have hI := hagree (sel y.2.1) j y.2.1 (hsel y.2.1) y.2.2
    show y.1.2 i ∈ Ioo (((σ j).intervals i).lo 0 (r j y.2))
      (((σ j).intervals i).hi (Fin.last (k i)) (r j y.2))
    rw [← (hI.1 i 0).1, ← (hI.1 i (Fin.last _)).2]
    exact hpb i
  have hchart : ∀ β, ∃ N : ℕ, (∀ p ∈ M β, ∀ t, N ≤ t → p.1.1 t = 0) ∧
      IsFibrewiseSubmanifold D (inclPoint N ⁻¹' M β) := by
    intro β
    choose N hN using fun j ↦ ((σ j).isBordismFamily β).exists_chart_le
    obtain ⟨N₀, hN₀⟩ : BddAbove (range N) := (finite_range N).bddAbove
    refine ⟨N₀, fun p hp t ht ↦ (hN _ N₀ (hN₀ ⟨sel p.2, rfl⟩)).1 _ hp t ht,
      IsFibrewiseSubmanifold.of_closedCover hC (fun x ↦ ⟨sel x, hsel x⟩) fun j ↦ ?_⟩
    convert (hN j N₀ (hN₀ ⟨j, rfl⟩)).2.preimage (r j).continuous using 1
    ext y
    exact hM β j y.2 _
  have hfam : ∀ β, IsBordismFamilyOfDim D I (M β) := fun β ↦
    .intro (mem_box := hbox β)
      (exists_chart := hchart β)
      (isClosed := hclosed β)
      (proper := fun K hK hKI ↦ isCompact_of_isClosed_of_bounded (hclosed β) (hbdd β) hK hKI)
      (bounded := hbdd β)
      (submersive := fun p hp i t ht ↦ by
        have := ((σ (sel p.2)).isBordismFamily β).submersive _ hp i t ht
        have heq : fibre (M β) p.2 =
            fibre ((σ (sel p.2)).part β) (r (sel p.2) ⟨p.2, hsel p.2⟩) :=
          Set.ext fun e ↦ hM β _ ⟨p.2, hsel p.2⟩ e
        simpa only [verticalTangent, heq] using this)
  refine ⟨⟨I, M, hfam, fun β γ hne ↦ disjoint_left.2 fun p hp hq ↦
      disjoint_left.1 ((σ (sel p.2)).disjoint hne) hp hq⟩,
    fun j x ↦ ⟨fun i t ↦ ?_, fun e β ↦ hM β j x e⟩⟩
  exact (hagree (sel x.1) j x.1 (hsel x.1) x.2).1 i t

end BordismFamilyOfDim

end Canon.Bordism

namespace Canon

open Bordism

variable {n : ℕ}

/-- A horn of families of bordisms has a filler each of whose members is a member of a face. -/
theorem exists_hornFiller_sameMember {D : ℕ} {A : SegalGamma × (MultiSimplex n)ᵒᵖ} {l : ℕ}
    {i : Fin (l + 2)} {f : ∀ j : Fin (l + 2), j ≠ i → ((Δ[l] : SSet.{0}) ⟶ (PBordOfDim D n).obj A)}
    (hf : SSet.horn.IsCompatible f) :
    ∃ τ : (Δ[l + 1] : SSet.{0}) ⟶ (PBordOfDim D n).obj A,
      (∀ j hj, SSet.stdSimplex.δ j ≫ τ = f j hj) ∧ ∀ s, ∃ (j : {j // j ≠ i}) (u : _),
        BordismFamilyOfDim.SameMember (SSet.yonedaEquiv τ) s (SSet.yonedaEquiv (f j.1 j.2)) u := by
  let σ : {j // j ≠ i} → BordismFamilyOfDim D n A.1.card (fun i ↦ (A.2.unop i).len) l := fun j ↦
    SSet.yonedaEquiv (f j.1 j.2)
  have hσ : ∀ j k a b, TopologicalSimplex.map (SimplexCategory.δ j.1) a =
      TopologicalSimplex.map (SimplexCategory.δ k.1) b → (σ j).SameMember a (σ k) b :=
    horn_face_agree hf (fun x a y b ↦ BordismFamilyOfDim.SameMember x a y b)
      (fun _ _ ↦ ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩) (fun _ _ _ _ ↦ .symm)
      fun q _ x x' g g' he c ↦ by
        have he' : BordismFamilyOfDim.reindex x some (fun _ ↦ OrderHom.id) g =
            BordismFamilyOfDim.reindex x' some (fun _ ↦ OrderHom.id) g' := he
        exact (BordismFamilyOfDim.sameMember_reindex x g c).symm.trans
          (he' ▸ BordismFamilyOfDim.sameMember_reindex x' g' c)
  obtain ⟨C, r, hC, hcov, hface, hov⟩ := TopologicalSimplex.exists_hornRetraction i
  obtain ⟨τ, hτ⟩ := BordismFamilyOfDim.exists_glue hC hcov r σ
    fun j k x h h' ↦ hσ j k _ _ (hov j k x h h')
  refine ⟨SSet.yonedaEquiv.symm τ, fun j hj ↦ SSet.yonedaEquiv.injective ?_, fun s ↦ ?_⟩
  · refine (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_
    refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
    refine BordismFamilyOfDim.eq_of_sameMember (σ' := σ ⟨j, hj⟩) fun u ↦ ?_
    obtain ⟨hu, hr⟩ := hface ⟨j, hj⟩ u
    have h := hτ ⟨j, hj⟩ ⟨_, hu⟩
    rw [hr] at h
    exact (BordismFamilyOfDim.sameMember_reindex τ (SimplexCategory.δ j) u).trans h
  · obtain ⟨j, hj⟩ := hcov s
    exact ⟨j, r j ⟨s, hj⟩,
      Eq.subst (motive := fun z ↦ BordismFamilyOfDim.SameMember z s (σ j) _)
        (SSet.yonedaEquiv (X := (PBordOfDim D n).obj A).apply_symm_apply τ).symm (hτ j ⟨s, hj⟩)⟩

/-- The values of the Gamma-space of bordisms of any dimension are Kan complexes. -/
theorem kanComplex_pBordOfDim (D : ℕ) (A : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex ((PBordOfDim D n).obj A) := by
  refine SSet.KanComplex.iff.2 fun l i f hf ↦ ?_
  obtain ⟨τ, hτ, -⟩ := exists_hornFiller_sameMember hf
  exact ⟨τ, hτ⟩

end Canon
