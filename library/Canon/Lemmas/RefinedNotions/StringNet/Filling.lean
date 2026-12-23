import Canon.Lemmas.RefinedNotions.StringNet.Polar
import Canon.Lemmas.Published5.StringNet.CollarMap

/-!
# Surfaces with discs glued to the boundary circles

A surface with parametrised boundary circles becomes a surface without boundary when a disc is glued
to each circle. The centre of each disc is a marked point.

## Main definitions and results

* `RefinedNotions.StringNet.IsFilling`: a surface with discs glued to its boundary circles.
* `RefinedNotions.StringNet.IsFilling.exists_height`: a closed set off a marked point lies above some
  height.
* `RefinedNotions.StringNet.IsFilling.insert_mem_nhds`: the part of a collar below a height and the
  marked point form a neighbourhood of it.
* `RefinedNotions.StringNet.IsFilling.injective`: the marked points differ.
-/

namespace RefinedNotions.StringNet

open Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {T : Type t} [TopologicalSpace T]
  [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type}

/-- A disc is glued to each boundary circle of the surface `Σ` (Kirillov, page 20). The surface with
the discs is `T`. The standard disc `h a` is glued to the circle `a`, and the collar that is added
to `Σ` outside this circle is the disc without its centre, which is the marked point. Kirillov's
marked point lies on the circle, with the direction of the radius to the centre; slid along this
radius it is the centre. -/
structure IsFilling (c : Collars σ A) (τ : SurfaceOrientation T) (ι : S → T) (h : A → ℂ → T) :
    Prop where
  /-- The surface with the collars lies in the surface with the discs. -/
  isSurfaceEmbedding : IsSurfaceEmbedding σ τ ι
  /-- Only the marked points are missing. -/
  range_eq : range ι = (range fun a => h a squareCentre)ᶜ
  /-- The discs are embedded and positively oriented. -/
  disc : ∀ a, IsEmbeddedDisc τ univ (h a)
  /-- The collar below a boundary circle is the disc in polar coordinates. -/
  collar : ∀ a, ∀ x : Cylinder, x.2 ≤ 0 → ι (c.map a x) = h a (polar x)

namespace IsFilling

variable {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}

theorem apply_ne (H : IsFilling c τ ι h) (x : S) (a : A) : ι x ≠ h a squareCentre := fun e =>
  (H.range_eq ▸ mem_range_self x : ι x ∈ (range fun a => h a squareCentre)ᶜ) ⟨a, e.symm⟩

/-- Downwards the collars run into the marked points. -/
theorem tendsto (H : IsFilling c τ ι h) (a : A) :
    Tendsto (fun x => ι (c.map a x)) (comap Prod.snd atBot) (𝓝 (h a squareCentre)) := by
  have h0 : ∀ᶠ x : Cylinder in comap Prod.snd atBot, x.2 ≤ 0 :=
    (eventually_le_atBot (0 : ℝ)).comap Prod.snd
  refine Tendsto.congr' (h0.mono fun x hx => (H.collar a x hx).symm)
    (Tendsto.comp (continuousOn_disc (H.disc a) squareCentre ?_)
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_polar, h0.mono fun x hx => polar_mem hx⟩))
  exact interior_subset squareCentre_mem_interior

/-- A closed set that does not contain the marked point lies above some height of the collar. -/
theorem exists_height (H : IsFilling c τ ι h) {K : Set T} (hK : IsClosed K) {a : A}
    (ha : h a squareCentre ∉ K) : ∃ m : ℝ, ∀ x : Cylinder, x.2 ≤ m → ι (c.map a x) ∉ K := by
  obtain ⟨s, hs, h'⟩ := H.tendsto a (hK.isOpen_compl.mem_nhds ha)
  obtain ⟨m, hm⟩ := mem_atBot_sets.1 hs
  exact ⟨m, fun x hx => h' (hm _ hx)⟩

/-- **The part of a collar below a height and the marked point** are a neighbourhood of it. -/
theorem insert_mem_nhds (H : IsFilling c τ ι h) (a : A) (m : ℝ) :
    insert (h a squareCentre) (ι '' (c.map a '' {x | x.2 < m})) ∈ 𝓝 (h a squareCentre) := by
  have := τ.t2Space
  have hg : Continuous fun z => rectGauge (1 / 2) (1 / 2) (z - squareCentre) := by
    unfold rectGauge
    fun_prop
  refine mem_of_superset ((isOpen_image_disc (H.disc a) (isOpen_openUnitSquare.inter
    (isOpen_Iio.preimage hg)) inter_subset_left).mem_nhds (mem_image_of_mem _
      ⟨squareCentre_mem, (by simpa [rectGauge] using radius_pos m :
        rectGauge (1 / 2) (1 / 2) (squareCentre - squareCentre) < radius m)⟩)) ?_
  rintro _ ⟨z, ⟨hz, hm⟩, rfl⟩
  by_cases h0 : z = squareCentre
  · exact .inl (congrArg _ h0)
  obtain ⟨x, hx, rfl⟩ := exists_polar_eq (openUnitSquare_subset hz) h0
  exact .inr ⟨_, ⟨x, strictMono_radius.lt_iff_lt.1 ((rectGauge_polar x).symm.trans_lt hm), rfl⟩,
    H.collar a x hx⟩

/-- The marked points of different circles differ. -/
theorem injective (H : IsFilling c τ ι h) : Function.Injective fun a => h a squareCentre := by
  intro a b e
  by_contra hab
  have hb := H.insert_mem_nhds b 0
  rw [← show h a squareCentre = h b squareCentre from e] at hb
  obtain ⟨s, hs, h'⟩ := H.tendsto a hb
  obtain ⟨l, hl⟩ := mem_atBot_sets.1 hs
  rcases h' (show (proj ⟨0, l⟩ : Cylinder) ∈ Prod.snd ⁻¹' s from hl l le_rfl) with
    h2 | ⟨_, ⟨y, -, rfl⟩, h2⟩
  · exact H.apply_ne _ a h2
  · exact hab (c.eq_of_map_eq (H.isSurfaceEmbedding.injective h2)).1.symm

end IsFilling

end RefinedNotions.StringNet
