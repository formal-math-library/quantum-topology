import Canon.Lemmas.Tangle.Higher.LittleDisks.Recoord
import Canon.Tangle.Higher.LittleDisks

/-!
# The framed points of a family of framed tangles

A family of framed tangles is determined by its intervals and by its framed points: the points of
its manifold with the planes of the framing there, as functions of the time.  The constructions of
families are described by what they do to framed points.

## Main results

* `HigherTangle.TangSimplex.framedPoints`: the framed points of a family.
* `HigherTangle.TangSimplex.ext_framedPoints`: they determine it, together with the intervals.
* `HigherTangle.TangSimplex.exists_framedPoints_eq_iUnion`: unions of families.
-/

namespace HigherTangle

open HigherBord

variable {r d e n r' e' l l' : ℕ} {K K' : Fin (e + n) → ℕ} {K'' : Fin (e' + n) → ℕ}

/-- The coordinates of a point as one vector. -/
def pointVec (x : Total r d l) : EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
  WithLp.toLp 2 (Sum.elim x.1 x.2.1)

/-- A point with a plane for each time. -/
abbrev FramedPoint (r d l : ℕ) : Type :=
  Total r d l × (unitInterval → Submodule ℝ (EuclideanSpace ℝ (Fin r ⊕ Fin d)))

/-- The points of a family of framed tangles with the planes of the framing. -/
def TangSimplex.framedPoints (σ : TangSimplex r e n K l) : Set (FramedPoint r (e + n) l) :=
  {p | ∃ h : pointVec p.1 ∈ fibre σ.M p.1.2.2,
    ∀ t, ((σ.framing p.1.2.2).toFun ⟨pointVec p.1, h⟩ t).toSubmodule = p.2 t}

/-- A framed point of a family is a point of its manifold. -/
theorem TangSimplex.mem_of_mem_framedPoints {σ : TangSimplex r e n K l}
    {p : FramedPoint r (e + n) l} (h : p ∈ σ.framedPoints) : p.1 ∈ σ.M :=
  h.1

/-- Every point of the manifold has planes. -/
theorem TangSimplex.exists_mem_framedPoints {σ : TangSimplex r e n K l} {x : Total r (e + n) l}
    (h : x ∈ σ.M) : ∃ H, (x, H) ∈ σ.framedPoints :=
  ⟨fun t => ((σ.framing x.2.2).toFun ⟨pointVec x, h⟩ t).toSubmodule, h, fun _ => rfl⟩

/-- The planes at a point are determined by the family. -/
theorem TangSimplex.eq_of_mem_framedPoints {σ : TangSimplex r e n K l} {x : Total r (e + n) l}
    {H H'} (h : (x, H) ∈ σ.framedPoints) (h' : (x, H') ∈ σ.framedPoints) : H = H' :=
  funext fun t => (h.2 t).symm.trans (h'.2 t)

/-- The intervals and the framed points determine a family. -/
theorem TangSimplex.ext_framedPoints {σ ρ : TangSimplex r e n K l} (hI : σ.I = ρ.I)
    (h : σ.framedPoints = ρ.framedPoints) : σ = ρ := by
  have hM : ∀ {σ ρ : TangSimplex r e n K l}, σ.framedPoints = ρ.framedPoints → σ.M ⊆ ρ.M :=
    fun h x hx => by
      obtain ⟨H, hH⟩ := exists_mem_framedPoints hx
      exact mem_of_mem_framedPoints (h.subset hH)
  refine TangSimplex.ext_framing (PBordSimplex.ext hI (Set.Subset.antisymm (hM h) (hM h.symm)))
    fun s v hv hv' t => RealGrassmannian.eq_of_toSubmodule_eq ?_
  have hp : ∀ (τ : TangSimplex r e n K l) (hv : v ∈ fibre τ.M s),
      (((fun i => v (Sum.inl i), fun j => v (Sum.inr j), s) : Total r (e + n) l),
        fun t => ((τ.framing s).toFun ⟨v, hv⟩ t).toSubmodule) ∈ τ.framedPoints := fun τ hv =>
    ⟨hv, fun t => congrArg _ (τ.framing_congr_point s (by
      ext i
      rcases i with i | i <;> rfl) _ _ t)⟩
  exact congrFun (eq_of_mem_framedPoints (h.subset (hp σ hv)) (hp ρ hv')) t

/-- The framed points of a part. -/
theorem TangSimplex.mem_framedPoints_reindex {σ : TangSimplex r e n K l}
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) {p : FramedPoint r (e + n) l} :
    p ∈ (σ.reindex g).framedPoints ↔
      p ∈ σ.framedPoints ∧ p.1.2 ∈ boxFamily fun i => (σ.I i).reindex (g i) :=
  ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- A framed point with its coordinates renamed. -/
noncomputable def FramedPoint.recoord {r d r' d' : ℕ} (ι : Fin r ⊕ Fin d ≃ Fin r' ⊕ Fin d')
    (p : FramedPoint r' d' l) : FramedPoint r d l :=
  (Total.recoord ι p.1, fun t => (p.2 t).comap
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ι).toLinearEquiv :
      EuclideanSpace ℝ (Fin r ⊕ Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r' ⊕ Fin d')))

/-- Renaming back. -/
theorem FramedPoint.recoord_recoord_symm {r d r' d' : ℕ} (ι : Fin r ⊕ Fin d ≃ Fin r' ⊕ Fin d')
    (p : FramedPoint r d l) : FramedPoint.recoord ι (FramedPoint.recoord ι.symm p) = p := by
  refine Prod.ext (Total.recoord_recoord_symm ι p.1) (funext fun t => ?_)
  refine (Submodule.comap_comp _ _ _).symm.trans ?_
  convert Submodule.comap_id (p.2 t)
  ext v i
  simp

/-- The framed points of a family read in other coordinates. -/
theorem TangSimplex.framedPoints_recoord (σ : TangSimplex r e n K l)
    (ι : Fin r ⊕ Fin (e + n) ≃ Fin r' ⊕ Fin (e' + n)) (hι I h1 h2 h3 h4 h5) :
    (σ.recoord (K' := K'') ι hι I h1 h2 h3 h4 h5).framedPoints =
      FramedPoint.recoord ι ⁻¹' σ.framedPoints := by
  ext p
  have hv : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ι).symm (pointVec p.1) =
      pointVec (Total.recoord ι p.1) := by
    ext i
    rw [piLpCongrLeft_symm_apply]
    rcases i with i | i <;> rfl
  refine exists_congr fun h => forall_congr' fun t => ?_
  have e := (RealGrassmannian.toSubmodule_transport (add_eq_of_equiv ι)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ι) _).trans (congrArg
      (fun P : RealGrassmannian (r + e) _ => P.toSubmodule.map
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ι).toLinearEquiv :
          EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin r' ⊕ Fin (e' + n))))
      (σ.framing_congr_point p.1.2.2 hv ((fibre_recoord ι σ.M p.1.2.2).subset h) h t))
  refine (iff_of_eq (congrArg (· = p.2 t) e)).trans ⟨fun h' => ?_, fun h' => ?_⟩
  · exact (Submodule.comap_map_eq_of_injective (LinearEquiv.injective _) _).symm.trans
      (congrArg _ h')
  · exact (congrArg _ h').trans (Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _) _)

/-- A part of a family has framed points of the family. -/
theorem TangSimplex.IsPart.framedPoints_subset {σ ρ : TangSimplex r e n K l}
    (h : σ.IsPart ρ) : σ.framedPoints ⊆ ρ.framedPoints :=
  fun _ hp => ⟨h.1 hp.1, fun t => (congrArg _ (h.2 _ _ hp.1 (h.1 hp.1) t)).trans (hp.2 t)⟩

/-- The framed points of a family that is covered by some of its parts. -/
theorem TangSimplex.framedPoints_eq_iUnion {ι : Sort*} {ρ : TangSimplex r e n K l}
    (σ : ι → TangSimplex r e n K l) (hM : ρ.M ⊆ ⋃ i, (σ i).M) (h : ∀ i, (σ i).IsPart ρ) :
    ρ.framedPoints = ⋃ i, (σ i).framedPoints := by
  refine Set.Subset.antisymm (fun p hp => ?_)
    (Set.iUnion_subset fun i => (h i).framedPoints_subset)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hM hp.1)
  obtain ⟨H, hH⟩ := exists_mem_framedPoints (x := p.1) hi
  obtain rfl : H = p.2 := eq_of_mem_framedPoints ((h i).framedPoints_subset hH) hp
  exact Set.mem_iUnion.2 ⟨i, hH⟩

/-- A finite family of simplices with the same intervals and pairwise disjoint manifolds has a
union. -/
theorem TangSimplex.exists_framedPoints_eq_iUnion {q : ℕ} (I : ∀ i, IntSimplex (K i) l)
    (σ : Fin q → TangSimplex r e n K l) (hI : ∀ j, (σ j).I = I)
    (hd : ∀ i j, i ≠ j → Disjoint (σ i).M (σ j).M) :
    ∃ ρ : TangSimplex r e n K l, ρ.I = I ∧ ρ.framedPoints = ⋃ j, (σ j).framedPoints := by
  obtain ⟨ρ, ⟨hρ, hM, hF⟩, -⟩ := TangSimplex.existsUnique_iUnion I σ hI hd
  exact ⟨ρ, hρ, framedPoints_eq_iUnion σ hM.subset fun j =>
    ⟨(Set.subset_iUnion (fun j => (σ j).M) j).trans hM.superset, hF j⟩⟩

/-- The framed points of an output of an operator of the little disks. -/
theorem DiskTuple.mem_framedPoints_operateAt {k p q : ℕ} {kk : Fin (0 + k) → ℕ}
    (f : DiskOperator r l p q) (T : DiskTuple r k kk l p) (j : Fin q)
    {x : FramedPoint r (0 + k) l} : x ∈ (operateAt f T j).framedPoints ↔
      ∃ i d, f.part i = some (j, d) ∧ x ∈ (d.move (T.tangle i)).framedPoints := by
  rw [TangSimplex.framedPoints_eq_iUnion
    (fun y : {y : Fin p × DiskFamily r l // f.part y.1 = some (j, y.2)} =>
      y.1.2.move (T.tangle y.1.1)) (fun x hx => ?_) fun y => isPart_operateAt f T y.2,
    Set.mem_iUnion]
  · exact ⟨fun ⟨y, hy⟩ => ⟨y.1.1, y.1.2, y.2, hy⟩, fun ⟨i, d, h, hx⟩ => ⟨⟨(i, d), h⟩, hx⟩⟩
  · obtain ⟨i, d, h, hx⟩ := (mem_operateAt_iff f T j x).1 hx
    exact Set.mem_iUnion.2 ⟨⟨(i, d), h⟩, hx⟩

end HigherTangle
